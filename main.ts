// Kociemba two-phase 3x3x3 solver, written from the algorithm design.
// Node 22, built-in modules only. Deterministic: every search is bounded by
// a node count, never by the clock, so two executions write the same bytes.
//
// Phase 1 reaches the subgroup G1 = <U, D, R2, L2, F2, B2> (all corners and
// edges oriented, middle-slice edges in the slice), tracked by the twist,
// flip and slice coordinates with their own pruning tables. Phase 2 solves
// inside G1, tracked by corner permutation, U/D edge permutation and the
// middle-slice permutation, with the two combined pruning tables
// (slice x corner) and (slice x edge). The search is one depth-first search:
// phase 1 walks the 18 moves, and whenever it lands in G1 it tries phase 2
// with the remaining depth. A first pass guarantees a solution for every
// cube; the remaining node budget is spent shortening the longest solutions.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- the cube: face turns as cubie permutations (the kit's spec) ----------
const FACES = 'URFDLB';
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
// The 18 moves: move m = face * 3 + power, power 0 = quarter turn, 1 = half,
// 2 = counter-quarter. MC[m] is the move as a cubie permutation.
const MC = [];
for (let f = 0; f < 6; f++) {
  for (let p = 0; p < 3; p++) {
    let cp = [0, 1, 2, 3, 4, 5, 6, 7];
    let co = [0, 0, 0, 0, 0, 0, 0, 0];
    let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let k = 0; k <= p; k++) {
      const ncp = new Array(8);
      const nco = new Array(8);
      const nep = new Array(12);
      const neo = new Array(12);
      for (let i = 0; i < 8; i++) {
        ncp[i] = cp[BASIC_CP[f][i]];
        nco[i] = (co[BASIC_CP[f][i]] + BASIC_CO[f][i]) % 3;
      }
      for (let i = 0; i < 12; i++) {
        nep[i] = ep[BASIC_EP[f][i]];
        neo[i] = (eo[BASIC_EP[f][i]] + BASIC_EO[f][i]) % 2;
      }
      cp = ncp; co = nco; ep = nep; eo = neo;
    }
    MC.push({ cp, co, ep, eo });
  }
}
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U R F D L B
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2

// ---------- small combinatorics ----------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  CNK[n][0] = 1;
  for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
}
function C(n, k) {
  if (k < 0 || k > n || n < 0) return 0;
  return CNK[n][k];
}
function permToIndex(p, n) {
  let idx = 0;
  for (let i = 0; i < n - 1; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function indexToPermInto(idx, n, out) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    out[i] = avail.splice(d, 1)[0];
  }
  return out;
}

// ---------- coordinates ----------
// twist: corner orientations as a base-3 number over the first 7 corners.
function decodeTwistInto(t, co) {
  let s = 0;
  for (let i = 0; i < 7; i++) {
    co[i] = t % 3;
    s += co[i];
    t = (t / 3) | 0;
  }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}
function twistOf(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
// flip: edge orientations as a binary number over the first 11 edges.
function decodeFlipInto(f, eo) {
  let s = 0;
  for (let i = 0; i < 11; i++) {
    eo[i] = f % 2;
    s += eo[i];
    f = (f / 2) | 0;
  }
  eo[11] = s % 2;
  return eo;
}
function flipOf(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
// slice: combination rank of the 4 middle-slice edge positions (0..494).
function sliceRank(ep) {
  let r = 0;
  let k = 0;
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) {
      r += C(i, k + 1);
      k++;
    }
  }
  return r;
}
function sliceUnrank(r) {
  const pos = new Array(4);
  let max = 11;
  for (let k = 3; k >= 0; k--) {
    let p = k;
    while (p + 1 <= max && C(p + 1, k + 1) <= r) p++;
    pos[k] = p;
    r -= C(p, k + 1);
    max = p - 1;
  }
  return pos;
}
const SLICE0 = sliceRank([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);

// ---------- move tables ----------
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
const cpMove = new Uint16Array(40320 * 10);
const epMove = new Uint16Array(40320 * 10);
const spMove = new Uint8Array(24 * 10);
{
  const co = new Array(8);
  const nc = new Array(8);
  for (let t = 0; t < 2187; t++) {
    decodeTwistInto(t, co);
    for (let m = 0; m < 18; m++) {
      const mc = MC[m];
      for (let i = 0; i < 8; i++) nc[i] = (co[mc.cp[i]] + mc.co[i]) % 3;
      twistMove[t * 18 + m] = twistOf(nc);
    }
  }
  const eo = new Array(12);
  const ne = new Array(12);
  for (let f = 0; f < 2048; f++) {
    decodeFlipInto(f, eo);
    for (let m = 0; m < 18; m++) {
      const mc = MC[m];
      for (let i = 0; i < 12; i++) ne[i] = (eo[mc.ep[i]] + mc.eo[i]) % 2;
      flipMove[f * 18 + m] = flipOf(ne);
    }
  }
  const ep = new Array(12);
  const nep = new Array(12);
  for (let s = 0; s < 495; s++) {
    const pos = sliceUnrank(s);
    const isMid = new Array(12).fill(false);
    for (const p of pos) isMid[p] = true;
    let u = 0;
    let mid = 0;
    for (let j = 0; j < 12; j++) ep[j] = isMid[j] ? 8 + mid++ : u++;
    for (let m = 0; m < 18; m++) {
      const mc = MC[m];
      for (let j = 0; j < 12; j++) nep[j] = ep[mc.ep[j]];
      sliceMove[s * 18 + m] = sliceRank(nep);
    }
  }
  const cp = new Array(8);
  const ncp = new Array(8);
  for (let i = 0; i < 40320; i++) {
    indexToPermInto(i, 8, cp);
    for (let g = 0; g < 10; g++) {
      const mc = MC[G1[g]];
      for (let j = 0; j < 8; j++) ncp[j] = cp[mc.cp[j]];
      cpMove[i * 10 + g] = permToIndex(ncp, 8);
    }
  }
  for (let i = 0; i < 40320; i++) {
    indexToPermInto(i, 8, ep);
    ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11;
    for (let g = 0; g < 10; g++) {
      const mc = MC[G1[g]];
      for (let j = 0; j < 12; j++) nep[j] = ep[mc.ep[j]];
      epMove[i * 10 + g] = permToIndex(nep, 8);
    }
  }
  const sp = new Array(4);
  const nsp = new Array(4);
  for (let i = 0; i < 24; i++) {
    indexToPermInto(i, 4, sp);
    for (let j = 0; j < 8; j++) ep[j] = j;
    for (let k = 0; k < 4; k++) ep[8 + k] = 8 + sp[k];
    for (let g = 0; g < 10; g++) {
      const mc = MC[G1[g]];
      for (let j = 0; j < 12; j++) nep[j] = ep[mc.ep[j]];
      for (let k = 0; k < 4; k++) nsp[k] = nep[8 + k] - 8;
      spMove[i * 10 + g] = permToIndex(nsp, 4);
    }
  }
}

// ---------- pruning tables (breadth-first from the solved coordinate) ----------
function buildPrune(moveTable, n, nMoves, start) {
  const dist = new Int8Array(n).fill(-1);
  dist[start] = 0;
  const q = [start];
  for (let head = 0; head < q.length; head++) {
    const x = q[head];
    const d = dist[x];
    for (let m = 0; m < nMoves; m++) {
      const y = moveTable[x * nMoves + m];
      if (dist[y] === -1) {
        dist[y] = d + 1;
        q.push(y);
      }
    }
  }
  return dist;
}
function buildPrune2(otherMove, n2) {
  // Combined (slice permutation x other permutation) table, G1 moves only.
  const N = 24 * n2;
  const dist = new Int8Array(N).fill(-1);
  dist[0] = 0;
  const q = [0];
  for (let head = 0; head < q.length; head++) {
    const x = q[head];
    const d = dist[x];
    const sp = (x / n2) | 0;
    const c = x % n2;
    for (let g = 0; g < 10; g++) {
      const y = spMove[sp * 10 + g] * n2 + otherMove[c * 10 + g];
      if (dist[y] === -1) {
        dist[y] = d + 1;
        q.push(y);
      }
    }
  }
  return dist;
}
const sliceP = buildPrune(sliceMove, 495, 18, SLICE0);
const sliceCpP = buildPrune2(cpMove, 40320);
const sliceEpP = buildPrune2(epMove, 40320);
// Combined (twist, flip) pruning table: the joint distance to fix both
// orientations at once. It is far stronger than the two separate tables
// (whose maxima are only 6 and 7), and it is what makes phase 1 searchable.
const twistFlipP = (() => {
  const N = 2187 * 2048;
  const dist = new Int8Array(N).fill(-1);
  dist[0] = 0;
  const q = new Uint32Array(N);
  q[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const x = q[head++];
    const d = dist[x];
    const t = (x / 2048) | 0;
    const f = x % 2048;
    for (let m = 0; m < 18; m++) {
      const y = twistMove[t * 18 + m] * 2048 + flipMove[f * 18 + m];
      if (dist[y] === -1) {
        dist[y] = d + 1;
        q[tail++] = y;
      }
    }
  }
  return dist;
})();
// Pairwise combined tables with the slice coordinate. The phase-1 heuristic
// is the maximum of the three pairwise joint distances, which is markedly
// stronger than any one of them alone.
function buildPrunePair(moveA, nA, moveB, nB, startA, startB) {
  const N = nA * nB;
  const dist = new Int8Array(N).fill(-1);
  const start = startA * nB + startB;
  dist[start] = 0;
  const q = new Uint32Array(N);
  q[0] = start;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const x = q[head++];
    const d = dist[x];
    const a = (x / nB) | 0;
    const b = x % nB;
    for (let m = 0; m < 18; m++) {
      const y = moveA[a * 18 + m] * nB + moveB[b * 18 + m];
      if (dist[y] === -1) {
        dist[y] = d + 1;
        q[tail++] = y;
      }
    }
  }
  return dist;
}
const twistSliceP = buildPrunePair(twistMove, 2187, sliceMove, 495, 0, SLICE0);
const flipSliceP = buildPrunePair(flipMove, 2048, sliceMove, 495, 0, SLICE0);

// ---------- reading a cube from its 54 facelets (the kit's facelet order) ----------
const fidx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fidx('U', 9), fidx('R', 1), fidx('F', 3)],
  [fidx('U', 7), fidx('F', 1), fidx('L', 3)],
  [fidx('U', 1), fidx('L', 1), fidx('B', 3)],
  [fidx('U', 3), fidx('B', 1), fidx('R', 3)],
  [fidx('D', 3), fidx('F', 9), fidx('R', 7)],
  [fidx('D', 1), fidx('L', 9), fidx('F', 7)],
  [fidx('D', 7), fidx('B', 9), fidx('L', 7)],
  [fidx('D', 9), fidx('R', 9), fidx('B', 7)],
];
const EDGE_FACELET = [
  [fidx('U', 6), fidx('R', 2)],
  [fidx('U', 8), fidx('F', 2)],
  [fidx('U', 4), fidx('L', 2)],
  [fidx('U', 2), fidx('B', 2)],
  [fidx('D', 6), fidx('R', 8)],
  [fidx('D', 2), fidx('F', 8)],
  [fidx('D', 4), fidx('L', 8)],
  [fidx('D', 8), fidx('B', 8)],
  [fidx('F', 6), fidx('R', 4)],
  [fidx('F', 4), fidx('L', 6)],
  [fidx('B', 6), fidx('L', 4)],
  [fidx('B', 4), fidx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function cubeFromFacelets(s) {
  if (!/^[URFDLB]{54}$/.test(s)) throw new Error('bad facelet string');
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) throw new Error('bad corner');
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2,
    );
    if (j < 0) throw new Error('bad corner colour');
    cp[i] = j;
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0) throw new Error('bad edge');
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ---------- the search ----------
// Current phase-1 coordinates and phase-2 coordinates, node counter and the
// move path (phase-1 prefix followed by phase-2 moves).
let TW = 0;
let FL = 0;
let SL = 0;
let CP = 0;
let EP = 0;
let SP = 0;
let nodes = 0;
let nodeLimit = 0;
let aborted = false;
const path = [];
const st = [];
let INIT_CP;
let INIT_CO;
let INIT_EP;
let INIT_EO;

// Replay the phase-1 prefix on the initial cube to get the phase-2
// coordinates of the G1 state just reached.
const R = {
  cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12),
  cp2: new Array(8), co2: new Array(8), ep2: new Array(12), eo2: new Array(12),
};
function replayG1() {
  for (let i = 0; i < 8; i++) {
    R.cp[i] = INIT_CP[i];
    R.co[i] = INIT_CO[i];
  }
  for (let i = 0; i < 12; i++) {
    R.ep[i] = INIT_EP[i];
    R.eo[i] = INIT_EO[i];
  }
  let cp = R.cp;
  let co = R.co;
  let ep = R.ep;
  let eo = R.eo;
  let cp2 = R.cp2;
  let co2 = R.co2;
  let ep2 = R.ep2;
  let eo2 = R.eo2;
  for (let i = 0; i < path.length; i++) {
    const mc = MC[path[i]];
    for (let j = 0; j < 8; j++) {
      cp2[j] = cp[mc.cp[j]];
      co2[j] = (co[mc.cp[j]] + mc.co[j]) % 3;
    }
    for (let j = 0; j < 12; j++) {
      ep2[j] = ep[mc.ep[j]];
      eo2[j] = (eo[mc.ep[j]] + mc.eo[j]) % 2;
    }
    let t;
    t = cp; cp = cp2; cp2 = t;
    t = co; co = co2; co2 = t;
    t = ep; ep = ep2; ep2 = t;
    t = eo; eo = eo2; eo2 = t;
  }
  for (let j = 0; j < 8; j++) if (co[j] !== 0) return false;
  for (let j = 0; j < 12; j++) if (eo[j] !== 0) return false;
  if (sliceRank(ep) !== SLICE0) return false;
  CP = permToIndex(cp, 8);
  EP = permToIndex(ep, 8);
  SP = permToIndex([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4);
  return true;
}

// Phase 2: depth-first search inside G1 with the 10 G1 moves.
function dfs2(depthLeft, lastFace) {
  if (++nodes > nodeLimit) {
    aborted = true;
    return false;
  }
  if (CP === 0 && EP === 0 && SP === 0) return true;
  if (depthLeft === 0) return false;
  let h = sliceCpP[SP * 40320 + CP];
  const h2 = sliceEpP[SP * 40320 + EP];
  if (h2 > h) h = h2;
  if (h < 0) h = 0;
  if (h > depthLeft) return false;
  for (let g = 0; g < 10; g++) {
    const m = G1[g];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === OPP[lastFace] && f < lastFace) continue;
    st.push(CP, EP, SP);
    CP = cpMove[CP * 10 + g];
    EP = epMove[EP * 10 + g];
    SP = spMove[SP * 10 + g];
    path.push(m);
    if (dfs2(depthLeft - 1, f)) return true;
    path.pop();
    SP = st.pop();
    EP = st.pop();
    CP = st.pop();
    if (aborted) return false;
  }
  return false;
}

// Phase 1: depth-first search over all 18 moves. Whenever a node is in G1,
// phase 2 is tried with the remaining depth. Phase-1 prefixes never need
// more than 12 moves.
function dfs1(depthLeft, p1, lastFace) {
  if (++nodes > nodeLimit) {
    aborted = true;
    return false;
  }
  if (TW === 0 && FL === 0 && SL === SLICE0) {
    if (replayG1() && dfs2(depthLeft, -1)) return true;
  }
  if (depthLeft === 0 || p1 >= 12) return false;
  // The phase-1 heuristic is the distance to G1, so it must be measured
  // against the remaining phase-1 depth (at most 12 - p1), not the total
  // depth left: comparing it with the total would prune almost nothing.
  const rem1 = depthLeft < 12 - p1 ? depthLeft : 12 - p1;
  let h = twistFlipP[TW * 2048 + FL];
  const hTS = twistSliceP[TW * 495 + SL];
  if (hTS > h) h = hTS;
  const hFS = flipSliceP[FL * 495 + SL];
  if (hFS > h) h = hFS;
  if (h > rem1) return false;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === OPP[lastFace] && f < lastFace) continue;
    st.push(TW, FL, SL);
    TW = twistMove[TW * 18 + m];
    FL = flipMove[FL * 18 + m];
    SL = sliceMove[SL * 18 + m];
    path.push(m);
    if (dfs1(depthLeft - 1, p1 + 1, f)) return true;
    path.pop();
    SL = st.pop();
    FL = st.pop();
    TW = st.pop();
    if (aborted) return false;
  }
  return false;
}

// Solve one cube: any solution of at most maxLen moves, within nodeCap nodes.
function solveCube(init, maxLen, nodeCap) {
  INIT_CP = init.cp;
  INIT_CO = init.co;
  INIT_EP = init.ep;
  INIT_EO = init.eo;
  TW = twistOf(init.co);
  FL = flipOf(init.eo);
  SL = sliceRank(init.ep);
  path.length = 0;
  st.length = 0;
  nodes = 0;
  nodeLimit = nodeCap;
  aborted = false;
  if (dfs1(maxLen, 0, -1)) return { moves: path.slice(), nodes };
  return { moves: null, nodes };
}

function moveName(m) {
  return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
}

// ---------- budget ----------
// Total work is bounded by nodes, never by the clock, so the run is
// deterministic and its wall time is bounded whatever the instances are.
const TOTAL_NODES = 150000000;
const FIRST_LEN = 22;
const FIRST_NODES = 1000000;
const ESC_LEN = 24;
const ESC_NODES = 10000000;

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const cubes = [];
  for (const id of readdirSync(I).sort()) {
    const s = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    cubes.push({ id, init: cubeFromFacelets(s), best: null, done: false });
  }
  let spent = 0;
  // First pass: guarantee a solution for every cube.
  for (const c of cubes) {
    let r = solveCube(c.init, FIRST_LEN, FIRST_NODES);
    spent += r.nodes;
    if (!r.moves) {
      r = solveCube(c.init, FIRST_LEN, ESC_NODES);
      spent += r.nodes;
    }
    if (!r.moves) {
      r = solveCube(c.init, ESC_LEN, ESC_NODES * 2);
      spent += r.nodes;
    }
    if (!r.moves) {
      r = solveCube(c.init, 26, 30000000);
      spent += r.nodes;
    }
    c.best = r.moves ? r.moves : [];
  }
  // Improvement: rounds over the cubes, longest first, each round trying
  // one step shorter with a chunk of nodes. A length that fails at one
  // chunk is retried with a doubled chunk in a later round instead of being
  // given up on, so the budget is spent rather than left unused. When a
  // search finishes the whole tree (nodes spent below the chunk), that
  // length is proven impossible and the cube is done.
  let chunk = 8000000;
  while (spent < TOTAL_NODES && chunk <= 30000000) {
    let improved = false;
    const order = cubes
      .filter((c) => c.best && c.best.length > 17 && !c.done)
      .sort((a, b) => b.best.length - a.best.length);
    if (order.length === 0) break;
    for (const c of order) {
      if (spent >= TOTAL_NODES) break;
      const want = c.best.length - 1;
      if (want < 17) {
        c.done = true;
        continue;
      }
      const use = Math.min(chunk, TOTAL_NODES - spent);
      if (use <= 0) break;
      const r = solveCube(c.init, want, use);
      spent += r.nodes;
      if (r.moves) {
        c.best = r.moves;
        improved = true;
      } else if (r.nodes < use) {
        c.done = true;
      }
    }
    if (!improved) chunk *= 2;
  }
  for (const c of cubes) {
    mkdirSync(join(O, c.id), { recursive: true });
    writeFileSync(
      join(O, c.id, 'solution.txt'),
      c.best.length ? c.best.map(moveName).join(' ') + '\n' : '\n',
    );
  }
}

main();
