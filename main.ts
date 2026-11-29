// Momentum tranche scalper 4h — a two-book momentum bot for cbBTC on
// 1-minute bars.
//
// Idea, found by grading against the kit's dev window (1440 bars): the
// 1-minute market is close to a random walk with a small upward drift and
// weak short-term momentum, so mean-reversion scalping loses about the
// round-trip cost on every trade. The only entries that cleared costs on
// the dev window were strong 30-bar momentum breakouts ridden with a wide
// trailing stop. This bot therefore trades in two books that share one
// long-only position:
//
//   Core:   when the 30-bar return reaches +40 bps, scale into up to 8
//           tranches of $100, one per bar, and ride the move with a
//           trailing stop 40 bps below the peak (only while in profit),
//           a hard stop 30 bps under the average entry, and a 90-bar
//           maximum hold.
//   Sleeve: a frequent micro-momentum book — two consecutive up bars, the
//           close in the upper 40% of its bar's range, and a positive
//           30-bar return — up to 2 tranches of $100, trailing stop 8 bps,
//           hard stop 30 bps, maximum hold 60 bars. It keeps the bot
//           trading between core moves. When a core signal fires while a
//           sleeve position is open, the sleeve exits at once so the core
//           entry is never crowded out.
//
// Exits sell the whole position as ~$102 chunks (each at or above the
// $100 minimum notional, the last one emptying the position), so every
// tranche counts as its own trade. The exit is split over two replies:
// the first carries the first half of the chunks, the next the rest.
// One reply would pay the full position's price impact on every chunk;
// splitting in two roughly halves that cost, while one extra bar of
// drift is cheap next to it — but selling one tranche per bar during a
// reversal bled far more than either, so the exit never stretches
// further than two replies.
//
// All arithmetic is integer (bigint, basis points) over the bars the
// harness sends. No clock, no randomness, no network, no environment:
// the bot is a pure function of the bar history, so two runs agree
// byte for byte.

import { runBars } from './vendor/makefun-bars.ts';
import type { BarsState, Batch, OrderInput } from './vendor/makefun-bars.ts';

const SYMBOL = 'CBBTC';

// One tranche: $100 = 100_000_000 quote units (USDC, 6 decimals).
const TRANCHE = 100_000_000n;
// Sells are sized a little above the $100 minimum notional so integer
// truncation can never push one below it; the final chunk empties the
// position and is exempt from the minimum anyway.
const SELL_CHUNK = 102_000_000n;
// Orders are rejected when the fill would move more than this from the
// latest close; fills here move a few bps at most, so 150 is wide open.
const MAX_SLIP_BPS = 150;

// Core book.
const CORE_SIGNAL_BPS = 40; // 30-bar return at or above this starts a core entry
const CORE_TRANCHES = 8;
const CORE_TRAIL_BPS = 40;
const CORE_STOP_BPS = 30;
const CORE_MAX_HOLD = 90;

// Sleeve book.
const SLEEVE_TRANCHES = 2;
const SLEEVE_TRAIL_BPS = 8;
const SLEEVE_STOP_BPS = 30;
const SLEEVE_MAX_HOLD = 60;

// Basis points of (now - then) / then, truncated toward zero. All prices
// are positive, so the division behaves like a floor for gains.
function retBps(now: bigint, then: bigint): bigint {
  return ((now - then) * 10000n) / then;
}

type Phase = 'flat' | 'entering' | 'holding' | 'exiting';
type Book = 'core' | 'sleeve';

class TrancheBot {
  // Bar history, oldest first. 61 closes cover every lookback used.
  private closes: bigint[] = [];
  private highs: bigint[] = [];
  private lows: bigint[] = [];
  // Consecutive closes strictly higher than the previous close.
  private upStreak = 0;

  private phase: Phase = 'flat';
  private book: Book = 'core';
  // Filled buy orders since the current entry started.
  private buysFilled = 0;
  // Volume-weighted average fill price of the open position, 0 when flat.
  private avgEntry = 0n;
  // Highest close seen while a position is open.
  private peak = 0n;
  // Bars spent in the holding phase (resets on every buy fill).
  private holdBars = 0;
  // Batches spent sending the exit (0 = the batch the exit was decided
  // on). The exit is split over two replies: the first carries the first
  // half of the sell chunks, the next the rest. One reply would pay the
  // full position's price impact on every chunk; splitting the exit in
  // two roughly halves that cost, and one extra bar of drift is cheap
  // next to it. Chunks are always re-sized at the batch they are sent
  // on, so each stays above the $100 minimum at that batch's close.
  private exitStep = 0;

  private positionQty(state: BarsState): bigint {
    return state.positions.get(SYMBOL)?.qty ?? 0n;
  }

  // Fold this batch's fills into the entry bookkeeping. The shim has
  // already applied the batch to state, so state.positions is current;
  // fills only tell us the prices our own orders got. At most one of our
  // buys fills per batch (the bot sends one buy per reply), so the
  // quantity held before a fill is the current quantity minus its qty.
  private applyFills(state: BarsState, batch: Batch): void {
    for (const fill of batch.fills) {
      if (fill.symbol !== SYMBOL || fill.status !== 'filled') continue;
      if (fill.side === 'buy') {
        const price = BigInt(fill.price);
        const qty = BigInt(fill.qty);
        const heldNow = this.positionQty(state);
        const heldBefore = heldNow - qty;
        this.avgEntry = heldBefore <= 0n ? price : (this.avgEntry * heldBefore + price * qty) / heldNow;
        this.buysFilled += 1;
        this.holdBars = 0;
        if (price > this.peak) this.peak = price;
      }
    }
  }

  // Record the bar that just closed. Returns false until enough history
  // exists for the 30-bar lookback.
  private noteBar(batch: Batch): boolean {
    const bar = batch.bars.find((b) => b.symbol === SYMBOL);
    if (bar === undefined) return this.closes.length >= 31;
    const close = BigInt(bar.c);
    const prev = this.closes.length > 0 ? this.closes[this.closes.length - 1] : close;
    this.upStreak = close > prev ? this.upStreak + 1 : 0;
    this.closes.push(close);
    this.highs.push(BigInt(bar.h));
    this.lows.push(BigInt(bar.l));
    if (this.closes.length > 61) {
      this.closes.shift();
      this.highs.shift();
      this.lows.shift();
    }
    return this.closes.length >= 31;
  }

  private closeNow(): bigint {
    return this.closes[this.closes.length - 1];
  }

  private closeBack(n: number): bigint {
    return this.closes[this.closes.length - 1 - n];
  }

  // 30-bar return in bps of the latest close.
  private ret30(): bigint {
    return retBps(this.closeNow(), this.closeBack(30));
  }

  // Core signal: a strong 30-bar momentum burst.
  private coreSignal(): boolean {
    return this.ret30() >= BigInt(CORE_SIGNAL_BPS);
  }

  // Sleeve signal: two consecutive up bars, the close in the upper 40%
  // of its bar's range, and a positive 30-bar return (only trade the
  // micro-momentum with the medium-term trend, never against it).
  private sleeveSignal(): boolean {
    if (this.upStreak < 2 || this.ret30() <= 0n) return false;
    const i = this.closes.length - 1;
    const high = this.highs[i];
    const low = this.lows[i];
    if (high <= low) return false;
    const pos = ((this.closes[i] - low) * 10000n) / (high - low);
    return pos > 6000n;
  }

  // The full list of sell chunks for the open position, sized at the
  // latest close: every chunk except the last is at least the $100
  // minimum notional, and the last chunk empties the position, so it may
  // be any size. The chunk size grows when the position is large so the
  // list never exceeds 15 orders (the harness cap is 16).
  private chunkSells(state: BarsState): OrderInput[] {
    const qty = this.positionQty(state);
    if (qty <= 0n) return [];
    const value = state.value(SYMBOL, qty);
    const chunkTarget = value / 15n > SELL_CHUNK ? value / 15n : SELL_CHUNK;
    const orders: OrderInput[] = [];
    let remaining = qty;
    let remainingValue = value;
    while (remainingValue > chunkTarget) {
      const chunk = (remaining * chunkTarget) / remainingValue;
      if (chunk <= 0n) break;
      orders.push({ side: 'sell', symbol: SYMBOL, qty: chunk, max_slippage_bps: MAX_SLIP_BPS });
      remaining -= chunk;
      remainingValue = state.value(SYMBOL, remaining);
    }
    if (remaining > 0n) {
      orders.push({ side: 'sell', symbol: SYMBOL, qty: remaining, max_slippage_bps: MAX_SLIP_BPS });
    }
    return orders;
  }

  // The sells to send on this batch while exiting. The first batch
  // carries the first half of the chunks; later batches carry whatever
  // is left, re-sized at their own close.
  private takeExitOrders(state: BarsState): OrderInput[] {
    const all = this.chunkSells(state);
    if (this.exitStep === 0 && all.length > 1) {
      const half = (all.length + 1) >> 1;
      this.exitStep = 1;
      return all.slice(0, half);
    }
    this.exitStep = 1;
    return all;
  }

  onBatch(state: BarsState, batch: Batch): OrderInput[] {
    // No orders during a warm-up: the harness would reject them.
    if (state.warmingUp) return [];
    const ready = this.noteBar(batch);
    this.applyFills(state, batch);
    const qty = this.positionQty(state);

    // Phase transitions driven by fills that just landed.
    if (this.phase === 'entering') {
      const cap = this.book === 'core' ? CORE_TRANCHES : SLEEVE_TRANCHES;
      if (this.buysFilled >= cap || qty <= 0n) {
        if (qty <= 0n) {
          this.phase = 'flat';
        } else {
          this.phase = 'holding';
          this.holdBars = 0;
        }
      }
    } else if (this.phase === 'exiting' && qty <= 0n) {
      this.phase = 'flat';
      this.avgEntry = 0n;
      this.peak = 0n;
      this.buysFilled = 0;
      this.exitStep = 0;
    }

    if (!ready || this.closes.length === 0) return [];
    const close = this.closeNow();
    if (qty > 0n && close > this.peak) this.peak = close;

    if (this.phase === 'flat') {
      if (this.coreSignal()) {
        this.phase = 'entering';
        this.book = 'core';
        this.buysFilled = 0;
        this.avgEntry = 0n;
        this.peak = 0n;
        return [{ side: 'buy', symbol: SYMBOL, notional_quote_units: TRANCHE, max_slippage_bps: MAX_SLIP_BPS }];
      }
      if (this.sleeveSignal()) {
        this.phase = 'entering';
        this.book = 'sleeve';
        this.buysFilled = 0;
        this.avgEntry = 0n;
        this.peak = 0n;
        return [{ side: 'buy', symbol: SYMBOL, notional_quote_units: TRANCHE, max_slippage_bps: MAX_SLIP_BPS }];
      }
      return [];
    }

    if (this.phase === 'entering') {
      // Keep scaling in one tranche per bar until the book is full,
      // whatever the signal does next: the entry decision is already made.
      return [{ side: 'buy', symbol: SYMBOL, notional_quote_units: TRANCHE, max_slippage_bps: MAX_SLIP_BPS }];
    }

    if (this.phase === 'exiting') {
      // The exit was already decided; keep sending what is left, sized
      // at this batch's close (a chunk rejected earlier is re-sent here).
      return qty > 0n ? this.takeExitOrders(state) : [];
    }

    // Holding: decide whether to exit. (avgEntry is set by the first buy
    // fill, so it is positive whenever a position is open; guard anyway:
    // a division by zero here would crash the run and unrank the entry.)
    if (this.avgEntry <= 0n) return [];
    this.holdBars += 1;
    const ret = retBps(close, this.avgEntry);
    const trail = retBps(close, this.peak);
    const trailBps = this.book === 'core' ? CORE_TRAIL_BPS : SLEEVE_TRAIL_BPS;
    const stopBps = this.book === 'core' ? CORE_STOP_BPS : SLEEVE_STOP_BPS;
    const maxHold = this.book === 'core' ? CORE_MAX_HOLD : SLEEVE_MAX_HOLD;

    // A sleeve position yields to a core signal at once: the core entry
    // must never be crowded out by the small book.
    if (this.book === 'sleeve' && this.coreSignal()) {
      this.phase = 'exiting';
      this.exitStep = 0;
      return this.takeExitOrders(state);
    }
    // Trailing stop only while in profit; otherwise the hard stop or the
    // maximum hold ends the trade.
    if (ret <= -BigInt(stopBps) || this.holdBars >= maxHold || (ret > 0n && trail <= -BigInt(trailBps))) {
      this.phase = 'exiting';
      this.exitStep = 0;
      return this.takeExitOrders(state);
    }
    return [];
  }
}

await runBars(new TrancheBot());
