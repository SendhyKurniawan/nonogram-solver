// Nonogram solver. Line solving rarely settles these puzzles, so: belief propagation between row and column clues
// guides a decimation (fix the surest cells, line-solve, repeat) to a near-solution, which seeds a CDCL SAT solver
// (each line encoded as its automaton, so unit propagation is exact line solving) as phases and decision order.
// Two BP settings are tried in turn; any grid that meets every clue scores, so one model is enough.
// Deterministic: no clock and no randomness; effort is bounded by a conflict budget.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

export function parse(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  const rows = [], cols = [];
  for (let r = 0; r < h; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < w; c++) cols.push(clue(lines[1 + h + c]));
  return { w, h, rows, cols };
}

// ---------- CDCL ----------
// Literal of var v: 2v (true) / 2v+1 (false). Constants TRUE = -2, FALSE = -1 are folded away by addClause.
const TRUE = -2, FALSE = -1;
const neg = (l) => (l < 0 ? (l === TRUE ? FALSE : TRUE) : l ^ 1);

class Solver {
  constructor() { this.nVars = 0; this.clauses = []; this.units = []; this.ok = true; }
  newVar() { return this.nVars++; }
  addClause(lits) {
    const out = [];
    for (const l of lits) {
      if (l === TRUE) return;
      if (l === FALSE || out.includes(l)) continue;
      if (out.includes(l ^ 1)) return;
      out.push(l);
    }
    if (out.length === 0) this.ok = false;
    else if (out.length === 1) this.units.push(out[0]);
    else this.clauses.push(Int32Array.from(out));
  }

  // Returns the model (Int8Array, 1 true / -1 false per var) or null (unsatisfiable or out of budget).
  // decide: only vars below it are decided on (the rest must follow by propagation).
  solve(conflictLimit, phase, act0, decide = this.nVars) {
    if (!this.ok) return null;
    const n = this.nVars, clauses = this.clauses;
    const val = new Int8Array(n), level = new Int32Array(n), reason = new Int32Array(n).fill(-1);
    const act = Float64Array.from(act0);
    let inc = 1;
    const watches = Array.from({ length: 2 * n }, () => []);
    // Watch lists hold pairs (clause, blocker literal); a binary clause is stored as ~index and its blocker is the
    // other literal, so it never needs the clause itself except to record a reason.
    const watch = (ci) => {
      const c = clauses[ci], id = c.length === 2 ? ~ci : ci;
      watches[c[0]].push(id, c[1]); watches[c[1]].push(id, c[0]);
    };
    for (let ci = 0; ci < clauses.length; ci++) if (clauses[ci]) watch(ci);
    const trail = new Int32Array(n);
    let tsize = 0, qhead = 0;
    const lim = [];
    const litVal = (l) => ((l & 1) ? -val[l >> 1] : val[l >> 1]);
    const enqueue = (l, from) => { const v = l >> 1; val[v] = (l & 1) ? -1 : 1; level[v] = lim.length; reason[v] = from; trail[tsize++] = l; };

    // Max-heap of unassigned vars by activity; ties broken by index so the run is reproducible.
    const heap = [], pos = new Int32Array(n).fill(-1);
    const better = (a, b) => act[a] > act[b] || (act[a] === act[b] && a < b);
    const up = (i) => { const x = heap[i]; while (i > 0) { const p = (i - 1) >> 1; if (!better(x, heap[p])) break; heap[i] = heap[p]; pos[heap[i]] = i; i = p; } heap[i] = x; pos[x] = i; };
    const down = (i) => { const x = heap[i], m = heap.length; for (;;) { let c = 2 * i + 1; if (c >= m) break; if (c + 1 < m && better(heap[c + 1], heap[c])) c++; if (!better(heap[c], x)) break; heap[i] = heap[c]; pos[heap[i]] = i; i = c; } heap[i] = x; pos[x] = i; };
    const insert = (v) => { if (pos[v] >= 0) return; heap.push(v); up(heap.length - 1); };
    const popMax = () => { const x = heap[0], last = heap.pop(); pos[x] = -1; if (heap.length) { heap[0] = last; down(0); } return x; };
    for (let v = 0; v < decide; v++) insert(v);
    const bump = (v) => {
      if ((act[v] += inc) > 1e100) { for (let i = 0; i < n; i++) act[i] *= 1e-100; inc *= 1e-100; }
      if (pos[v] >= 0) up(pos[v]);
    };

    for (const u of this.units) { const x = litVal(u); if (x === -1) return null; if (x === 0) enqueue(u, -1); }

    const propagate = () => {
      while (qhead < tsize) {
        const falseLit = trail[qhead++] ^ 1;
        const ws = watches[falseLit], end = ws.length;
        let i = 0, j = 0;
        while (i < end) {
          const id = ws[i], blk = ws[i + 1];
          i += 2;
          const bv = litVal(blk);
          if (bv === 1) { ws[j++] = id; ws[j++] = blk; continue; }
          if (id < 0) {
            const ci = ~id;
            if (clauses[ci] === null) continue;
            ws[j++] = id; ws[j++] = blk;
            if (bv === -1) { while (i < end) ws[j++] = ws[i++]; ws.length = j; return ci; }
            const c = clauses[ci];
            c[0] = blk; c[1] = falseLit;
            enqueue(blk, ci);
            continue;
          }
          const c = clauses[id];
          if (c === null) continue;
          if (c[0] === falseLit) { c[0] = c[1]; c[1] = falseLit; }
          const first = c[0], fv = litVal(first);
          if (fv === 1) { ws[j++] = id; ws[j++] = first; continue; }
          let moved = false;
          for (let k = 2; k < c.length; k++) {
            if (litVal(c[k]) !== -1) { c[1] = c[k]; c[k] = falseLit; watches[c[1]].push(id, first); moved = true; break; }
          }
          if (moved) continue;
          ws[j++] = id; ws[j++] = first;
          if (fv === -1) { while (i < end) ws[j++] = ws[i++]; ws.length = j; return id; }
          enqueue(first, id);
        }
        ws.length = j;
      }
      return -1;
    };

    const seen = new Uint8Array(n);
    const analyze = (confl) => {
      const learnt = [0];
      let pathC = 0, p = -1, idx = tsize - 1;
      const cur = lim.length;
      for (;;) {
        const c = clauses[confl];
        for (let k = p === -1 ? 0 : 1; k < c.length; k++) {
          const v = c[k] >> 1;
          if (seen[v] || level[v] === 0) continue;
          seen[v] = 1; bump(v);
          if (level[v] === cur) pathC++; else learnt.push(c[k]);
        }
        while (!seen[trail[idx] >> 1]) idx--;
        p = trail[idx--];
        seen[p >> 1] = 0;
        if (--pathC === 0) break;
        confl = reason[p >> 1];
      }
      learnt[0] = p ^ 1;
      // Drop literals implied by the others (recursive minimization).
      const toClear = learnt.slice(1);
      const redundant = (q) => {
        const stack = [q], top = toClear.length;
        while (stack.length) {
          const c = clauses[reason[stack.pop() >> 1]];
          for (let k = 1; k < c.length; k++) {
            const v = c[k] >> 1;
            if (seen[v] || level[v] === 0) continue;
            if (reason[v] < 0) { for (let t = top; t < toClear.length; t++) seen[toClear[t] >> 1] = 0; toClear.length = top; return false; }
            seen[v] = 1; stack.push(c[k]); toClear.push(c[k]);
          }
        }
        return true;
      };
      let m = 1;
      for (let k = 1; k < learnt.length; k++) if (reason[learnt[k] >> 1] < 0 || !redundant(learnt[k])) learnt[m++] = learnt[k];
      learnt.length = m;
      for (const q of toClear) seen[q >> 1] = 0;
      let bt = 0, bi = 1;
      for (let k = 1; k < learnt.length; k++) { const lv = level[learnt[k] >> 1]; if (lv > bt) { bt = lv; bi = k; } }
      if (learnt.length > 1) { const t = learnt[1]; learnt[1] = learnt[bi]; learnt[bi] = t; }
      return [learnt, bt];
    };

    const cancelUntil = (lv) => {
      if (lim.length <= lv) return;
      const stop = lim[lv];
      for (let k = tsize - 1; k >= stop; k--) { const v = trail[k] >> 1; phase[v] = val[v]; val[v] = 0; reason[v] = -1; if (v < decide) insert(v); }
      tsize = qhead = stop; lim.length = lv;
    };

    const luby = (i) => {
      let size = 1, seq = 0;
      while (size < i + 1) { seq++; size = 2 * size + 1; }
      while (size - 1 !== i) { size = (size - 1) >> 1; seq--; i %= size; }
      return 2 ** seq;
    };

    // Learnt clauses, by index, and their LBD (distinct decision levels); half the worst are deleted periodically.
    const learnts = [], lbd = [];
    let nextReduce = 2000;
    const reduce = () => {
      learnts.sort((a, b) => lbd[a] - lbd[b] || a - b);
      const keep = [];
      for (let t = 0; t < learnts.length; t++) {
        const ci = learnts[t], c = clauses[ci];
        const locked = reason[c[0] >> 1] === ci && litVal(c[0]) === 1;
        if (t < learnts.length / 2 || lbd[ci] <= 2 || locked) keep.push(ci); else clauses[ci] = null;
      }
      learnts.length = 0; learnts.push(...keep);
    };
    let conflicts = 0;
    this.stats = () => conflicts;
    for (let restart = 0; ; restart++) {
      let budget = luby(restart) * 100;
      for (;;) {
        const confl = propagate();
        if (confl >= 0) {
          if (++conflicts > conflictLimit || lim.length === 0) return null;
          const [learnt, bt] = analyze(confl);
          cancelUntil(bt);
          if (learnt.length === 1) enqueue(learnt[0], -1);
          else {
            const ci = clauses.length;
            clauses.push(Int32Array.from(learnt));
            const lv = new Set(); for (const q of learnt) lv.add(level[q >> 1]);
            learnts.push(ci); lbd[ci] = lv.size;
            watch(ci);
            enqueue(learnt[0], ci);
          }
          inc /= 0.95;
          if (conflicts >= nextReduce) { reduce(); nextReduce = conflicts + 2000 + 300 * Math.floor(conflicts / 2000); }
          budget--;
          continue;
        }
        if (budget <= 0) { cancelUntil(0); break; }
        let v = -1;
        while (heap.length) { const x = popMax(); if (val[x] === 0) { v = x; break; } }
        if (v < 0) {
          for (let u = decide; u < n; u++) if (val[u] === 0) { v = u; break; }
          if (v < 0) return val;
        }
        lim.push(tsize);
        enqueue(2 * v + (phase[v] === 1 ? 0 : 1), -1);
      }
    }
  }
}

// ---------- encoding ----------
// One line as the automaton for 0* 1^L0 0+ 1^L1 ... 0*: states in a chain (gap G0, block 0's cells, gap G1, ...,
// gap Gk); a gap state loops on 0, every state steps to the next one, and a state is entered on 1 iff it is a block
// cell. Var q(i,s) = "after cells 0..i-1 the automaton is in s", kept only for states on some accepting path. Every
// live node needs a live predecessor and successor, and a cell's value needs a live node entered on it, so unit
// propagation removes exactly the nodes on no accepting path: as strong as exact line solving.
function encodeLine(s, cellVars, L) {
  const n = cellVars.length, k = L.length;
  const isGap = [];
  for (let j = 0; j < k; j++) { isGap.push(1); for (let o = 0; o < L[j]; o++) isGap.push(0); }
  isGap.push(1);
  const m = isGap.length;
  const fw = new Uint8Array((n + 1) * m), bw = new Uint8Array((n + 1) * m);
  fw[0] = 1;
  for (let i = 0; i < n; i++) for (let t = 0; t < m; t++) fw[(i + 1) * m + t] = (t > 0 && fw[i * m + t - 1]) || (isGap[t] && t > 0 && fw[i * m + t]) || (t === 0 && fw[i * m]) ? 1 : 0;
  bw[n * m + m - 1] = 1;
  if (k > 0) bw[n * m + m - 2] = 1;
  for (let i = n - 1; i >= 0; i--) for (let t = 0; t < m; t++) bw[i * m + t] = (t + 1 < m && bw[(i + 1) * m + t + 1]) || (isGap[t] && bw[(i + 1) * m + t]) ? 1 : 0;
  const q = new Int32Array((n + 1) * m).fill(FALSE);
  q[0] = TRUE;
  for (let i = 1; i <= n; i++) for (let t = 0; t < m; t++) if (fw[i * m + t] && bw[i * m + t]) q[i * m + t] = 2 * s.newVar();
  for (let i = 0; i < n; i++) {
    const x = 2 * cellVars[i], on1 = [neg(x)], on0 = [x];
    for (let t = 0; t < m; t++) {
      const nt = q[(i + 1) * m + t];
      if (nt === FALSE) continue;
      s.addClause([neg(nt), t > 0 ? q[i * m + t - 1] : FALSE, isGap[t] ? q[i * m + t] : FALSE]);
      s.addClause([neg(nt), isGap[t] ? neg(x) : x]);
      (isGap[t] ? on0 : on1).push(nt);
    }
    s.addClause(on1); s.addClause(on0);
    for (let t = 0; t < m; t++) {
      const nt = q[i * m + t];
      if (nt === FALSE) continue;
      s.addClause([neg(nt), t + 1 < m ? q[(i + 1) * m + t + 1] : FALSE, isGap[t] ? q[(i + 1) * m + t] : FALSE]);
    }
  }
}

const UNK = 0, FILL = 1, EMPTY = 2;
const MAXN = 128, MAXK = 70;
const EMP = new Int32Array(MAXN + 1);
const F = new Uint8Array((MAXK + 1) * (MAXN + 1));
const G = new Uint8Array((MAXK + 1) * (MAXN + 1));
const CAN_EMPTY = new Uint8Array(MAXN);
const FILL_DIFF = new Int32Array(MAXN + 1);

// Settle one line: out[i] gets the line's value at i given every placement of the blocks consistent with cells.
// Returns -1 on contradiction, else the number of cells newly set.
// [BP damping, batch fraction, conflict limit] per attempt; chosen on fresh draws of the generator's largest tiers.
const PORTFOLIO = [[0, 0.1, 800], [0.2, 0.1, 800]];

export function solveLine(cells, n, blocks, out) {
  const k = blocks.length, W = n + 1;
  EMP[0] = 0;
  for (let i = 0; i < n; i++) EMP[i + 1] = EMP[i] + (cells[i] === EMPTY ? 1 : 0);
  // F[j*W+i]: cells 0..i-1 explained by blocks 0..j-1
  F[0] = 1;
  for (let i = 1; i <= n; i++) F[i] = F[i - 1] && cells[i - 1] !== FILL ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const L = blocks[j - 1], base = j * W, prev = (j - 1) * W;
    F[base] = 0;
    for (let i = 1; i <= n; i++) {
      let ok = cells[i - 1] !== FILL && F[base + i - 1] === 1;
      if (!ok && i >= L && EMP[i] === EMP[i - L]) {
        const s = i - L;
        ok = s === 0 ? j === 1 : cells[s - 1] !== FILL && F[prev + s - 1] === 1;
      }
      F[base + i] = ok ? 1 : 0;
    }
  }
  if (!F[k * W + n]) return -1;
  // G[j*W+i]: cells i..n-1 explained by blocks j..k-1
  const kb = k * W;
  G[kb + n] = 1;
  for (let i = n - 1; i >= 0; i--) G[kb + i] = G[kb + i + 1] && cells[i] !== FILL ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const L = blocks[j], base = j * W, next = (j + 1) * W;
    G[base + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let ok = cells[i] !== FILL && G[base + i + 1] === 1;
      if (!ok && i + L <= n && EMP[i + L] === EMP[i]) {
        const e = i + L;
        ok = e === n ? j === k - 1 : cells[e] !== FILL && G[next + e + 1] === 1;
      }
      G[base + i] = ok ? 1 : 0;
    }
  }
  for (let i = 0; i <= n; i++) FILL_DIFF[i] = 0;
  for (let i = 0; i < n; i++) {
    CAN_EMPTY[i] = 0;
    if (cells[i] === FILL) continue;
    for (let j = 0; j <= k; j++) if (F[j * W + i] && G[j * W + i + 1]) { CAN_EMPTY[i] = 1; break; }
  }
  for (let j = 0; j < k; j++) {
    const L = blocks[j], fb = j * W, gb = (j + 1) * W;
    for (let s = 0; s + L <= n; s++) {
      if (EMP[s + L] !== EMP[s]) continue;
      if (!(s === 0 ? j === 0 : cells[s - 1] !== FILL && F[fb + s - 1] === 1)) continue;
      const e = s + L;
      if (!(e === n ? j === k - 1 : cells[e] !== FILL && G[gb + e + 1] === 1)) continue;
      FILL_DIFF[s]++; FILL_DIFF[e]--;
    }
  }
  let changed = 0, run = 0;
  for (let i = 0; i < n; i++) {
    run += FILL_DIFF[i];
    const cf = run > 0, ce = CAN_EMPTY[i] === 1;
    if (!cf && !ce) return -1;
    if (cells[i] !== UNK) { out[i] = cells[i]; continue; }
    const v = cf && ce ? UNK : cf ? FILL : EMPTY;
    out[i] = v;
    if (v !== UNK) changed++;
  }
  return changed;
}

// Sum-product over one line: cell i's weights a[i] (filled) and b[i] (empty) are the other line's messages. Writes
// to out[i] the line's message to cell i, P(filled) leaving cell i's own weights out, normalised.
const WF = new Float64Array((MAXK + 1) * (MAXN + 1)), WG = new Float64Array((MAXK + 1) * (MAXN + 1));
function lineMessages(n, L, a, b, out) {
  const k = L.length, W = n + 1;
  if (k === 0) { for (let i = 0; i < n; i++) out[i] = 0; return; }
  const run = (s, len) => { let p = 1; for (let t = s; t < s + len; t++) p *= a[t]; return p; };
  WF[0] = 1;
  for (let i = 1; i <= n; i++) WF[i] = WF[i - 1] * b[i - 1];
  for (let j = 1; j <= k; j++) {
    const Lj = L[j - 1], base = j * W, prev = (j - 1) * W;
    WF[base] = 0;
    for (let i = 1; i <= n; i++) {
      let v = WF[base + i - 1] * b[i - 1];
      const st = i - Lj;
      if (st >= 0) {
        const pre = st === 0 ? (j === 1 ? 1 : 0) : WF[prev + st - 1] * b[st - 1];
        if (pre > 0) v += pre * run(st, Lj);
      }
      WF[base + i] = v;
    }
  }
  const kb = k * W;
  WG[kb + n] = 1;
  for (let i = n - 1; i >= 0; i--) WG[kb + i] = WG[kb + i + 1] * b[i];
  for (let j = k - 1; j >= 0; j--) {
    const Lj = L[j], base = j * W, next = (j + 1) * W;
    WG[base + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = WG[base + i + 1] * b[i];
      const e = i + Lj;
      if (e <= n) {
        const post = e === n ? (j === k - 1 ? 1 : 0) : b[e] * WG[next + e + 1];
        if (post > 0) v += post * run(i, Lj);
      }
      WG[base + i] = v;
    }
  }
  const Z = WF[kb + n];
  for (let i = 0; i < n; i++) {
    let e = 0;
    for (let j = 0; j <= k; j++) e += WF[j * W + i] * WG[j * W + i + 1];
    // A cell its evidence fixes (a or b zero) gets 0.5: the message is multiplied by that zero anyway.
    const mEmpty = e, mFill = a[i] > 0 ? Math.max(0, Z - b[i] * e) / a[i] : 0;
    out[i] = Z > 0 && a[i] > 0 && b[i] > 0 && mFill + mEmpty > 0 ? mFill / (mFill + mEmpty) : 0.5;
  }
}

// Loopy belief propagation between row and column clues, R and C the rows' and columns' messages to each cell
// (warm-started), grid the cells already fixed (hard evidence). Writes each cell's belief that it is filled to bel.
function bp(p, grid, R, C, iters, damp, bel, F = null) {
  const { w, h, rows, cols } = p, N = w * h, EPS = 1e-4;
  const a = new Float64Array(MAXN), b = new Float64Array(MAXN), o = new Float64Array(MAXN);
  const clamp = (x) => (x < EPS ? EPS : x > 1 - EPS ? 1 - EPS : x);
  for (let it = 0; it < iters; it++) {
    for (let r = 0; r < h; r++) {
      let open = false;
      for (let c = 0; c < w; c++) { const i = r * w + c, x = C[i], y = F ? F[i] : 0.5; a[c] = grid[i] === EMPTY ? 0 : x * y; b[c] = grid[i] === FILL ? 0 : (1 - x) * (1 - y); if (!grid[i]) open = true; }
      if (!open) continue;
      lineMessages(w, rows[r], a, b, o);
      for (let c = 0; c < w; c++) R[r * w + c] = clamp(damp * R[r * w + c] + (1 - damp) * o[c]);
    }
    for (let c = 0; c < w; c++) {
      let open = false;
      for (let r = 0; r < h; r++) { const i = r * w + c, x = R[i], y = F ? F[i] : 0.5; a[r] = grid[i] === EMPTY ? 0 : x * y; b[r] = grid[i] === FILL ? 0 : (1 - x) * (1 - y); if (!grid[i]) open = true; }
      if (!open) continue;
      lineMessages(h, cols[c], a, b, o);
      for (let r = 0; r < h; r++) C[r * w + c] = clamp(damp * C[r * w + c] + (1 - damp) * o[r]);
    }
  }
  for (let i = 0; i < N; i++) {
    if (grid[i]) { bel[i] = grid[i] === FILL ? 1 : 0; continue; }
    const y = F ? F[i] : 0.5, f = R[i] * C[i] * y, e = (1 - R[i]) * (1 - C[i]) * (1 - y);
    bel[i] = f / (f + e);
  }
}

// Exact line solving of the dirty lines to a fixed point (rows 0..h-1, columns h..h+w-1); false on a contradiction.
function lineSolveGrid(p, grid, dirty) {
  const { w, h, rows, cols } = p;
  const cells = new Int8Array(MAXN), out = new Int8Array(MAXN);
  const queue = [], inQ = new Uint8Array(w + h);
  for (const d of dirty) if (!inQ[d]) { inQ[d] = 1; queue.push(d); }
  for (let qi = 0; qi < queue.length; qi++) {
    const d = queue[qi];
    inQ[d] = 0;
    if (d < h) {
      for (let c = 0; c < w; c++) cells[c] = grid[d * w + c];
      const k = solveLine(cells, w, rows[d], out);
      if (k < 0) return false;
      if (k > 0) for (let c = 0; c < w; c++) if (!cells[c] && out[c]) { grid[d * w + c] = out[c]; if (!inQ[h + c]) { inQ[h + c] = 1; queue.push(h + c); } }
    } else {
      const c = d - h;
      for (let r = 0; r < h; r++) cells[r] = grid[r * w + c];
      const k = solveLine(cells, h, cols[c], out);
      if (k < 0) return false;
      if (k > 0) for (let r = 0; r < h; r++) if (!cells[r] && out[r]) { grid[r * w + c] = out[r]; if (!inQ[r]) { inQ[r] = 1; queue.push(r); } }
    }
  }
  return true;
}

// Belief-propagation-guided decimation: fix the surest open cells (a fraction frac of them) to their likelier value,
// line-solve, re-run BP (damping damp), repeat until done or stuck. Returns a full guess at a solution (phase, 1 filled
// / -1 empty) and each cell's rank (cells fixed earlier rank higher), which seed the CDCL search.
function decimate(p, damp, frac) {
  const { w, h } = p, N = w * h;
  const grid = new Int8Array(N), R = new Float64Array(N).fill(0.5), C = new Float64Array(N).fill(0.5), bel = new Float64Array(N);
  const rank = new Float64Array(N);
  const all = Array.from({ length: w + h }, (_, d) => d);
  lineSolveGrid(p, grid, all);
  let round = 0, iters = DEC_FIRST;
  for (;;) {
    bp(p, grid, R, C, iters, damp, bel);
    iters = DEC_ITERS;
    const open = [];
    for (let i = 0; i < N; i++) if (!grid[i]) open.push(i);
    if (open.length === 0) break;
    const conf = (i) => Math.abs(bel[i] - 0.5);
    open.sort((x, y) => conf(y) - conf(x) || x - y);
    round++;
    let fixed = false;
    // The batch; else the surest cell alone; else that cell the other way (its likelier value fails here).
    const i0 = open[0], v0 = bel[i0] >= 0.5 ? FILL : EMPTY;
    for (const [size, flip] of [[Math.ceil(open.length * frac), 0], [1, 0], [1, 1]]) {
      const saved = grid.slice(), dirty = [];
      for (let t = 0; t < size; t++) { const i = open[t]; grid[i] = bel[i] >= 0.5 ? FILL : EMPTY; dirty.push(Math.floor(i / w), h + (i % w)); }
      if (flip) grid[i0] = v0 === FILL ? EMPTY : FILL;
      if (lineSolveGrid(p, grid, dirty)) { fixed = true; break; }
      grid.set(saved);
    }
    for (let i = 0; i < N; i++) if (grid[i] && !rank[i]) rank[i] = 1 / round;
    if (!fixed) break;
  }
  const phase = new Int8Array(N);
  for (let i = 0; i < N; i++) phase[i] = grid[i] ? (grid[i] === FILL ? 1 : -1) : bel[i] >= 0.5 ? 1 : -1;
  return { phase, rank, rounds: round, complete: grid.every((v) => v !== 0) };
}
const DEC_FIRST = 100, DEC_ITERS = 20; // BP sweeps before the first round, and per round after
export function solve(p) {
  const { w, h, rows, cols } = p;
  const s = new Solver();
  for (let i = 0; i < w * h; i++) s.newVar(); // cell (r, c) is var r * w + c
  const phase = new Array(w * h).fill(-1);
  for (let r = 0; r < h; r++) encodeLine(s, Array.from({ length: w }, (_, c) => r * w + c), rows[r]);
  for (let c = 0; c < w; c++) encodeLine(s, Array.from({ length: h }, (_, r) => r * w + c), cols[c]);
  while (phase.length < s.nVars) phase.push(-1);
  // Portfolio: each BP setting gets a short CDCL run seeded by its decimation (learnt clauses carry over).
  let model = null, conflicts = 0, attempts = 0, d;
  for (const [damp, frac, limit] of PORTFOLIO) {
    attempts++;
    d = decimate(p, damp, frac);
    const act0 = new Float64Array(s.nVars);
    for (let i = 0; i < w * h; i++) { phase[i] = d.phase[i]; act0[i] = d.rank[i]; }
    model = s.solve(limit, Int8Array.from(phase), act0, w * h);
    conflicts += s.stats();
    if (model) break;
  }
  const grid = new Uint8Array(w * h);
  if (model) for (let i = 0; i < w * h; i++) grid[i] = model[i] === 1 ? 1 : 0;
  return { rounds: d.rounds, complete: d.complete, grid, solved: !!model, vars: s.nVars, clauses: s.clauses.length, conflicts, attempts };
}

const runs = (a) => { const out = []; let r = 0; for (const v of a) { if (v) r++; else if (r) { out.push(r); r = 0; } } if (r) out.push(r); return out; };
export function satisfies(p, grid) {
  const { w, h, rows, cols } = p;
  for (let r = 0; r < h; r++) if (runs(grid.slice(r * w, r * w + w)).join() !== rows[r].join()) return false;
  for (let c = 0; c < w; c++) if (runs(Array.from({ length: h }, (_, r) => grid[r * w + c])).join() !== cols[c].join()) return false;
  return true;
}

export function render(grid, w, h) {
  let s = '';
  for (let r = 0; r < h; r++) {
    for (let c = 0; c < w; c++) s += grid[r * w + c] ? '#' : '.';
    s += '\n';
  }
  return s;
}

if (process.argv[1] && process.argv[1].endsWith('main.ts')) {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const p = parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    const r = solve(p);
    if (process.env.NONO_DEBUG) process.stderr.write(`${id} ${p.w}x${p.h} solved=${r.solved} valid=${satisfies(p, r.grid)} vars=${r.vars} clauses=${r.clauses}\n`);
    mkdirSync(join(O, id), { recursive: true, mode: 0o755 });
    writeFileSync(join(O, id, 'solution.txt'), render(r.grid, p.w, p.h), { mode: 0o644 });
  }
}
