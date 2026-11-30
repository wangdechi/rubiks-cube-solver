// Rubik's Cube solver for make.fun's rubiks-cube-solver-01.
//
// My own implementation of Kociemba's two-phase algorithm, written from the
// algorithm's published description. Nothing here is copied from another
// solver: the six face turns are derived at startup from 3D rotations, the
// coordinates and pruning tables are built by breadth-first search, and the
// search is an iterative-deepening two-phase search.
//
// The search counts nodes, never the clock, so two runs on the same set of
// cubes write byte-identical answers. The node budget is shared across the
// whole set: every cube first gets a small budget that reliably finds a
// solution, then the remaining budget is handed out in chunks to the cubes
// with the longest solutions so far, which is where extra nodes help most.
//
// Usage: node main.ts  (reads $MAKEFUN_INPUT_DIR or /input, writes
// $MAKEFUN_OUTPUT_DIR or /output, one solution.txt per instance).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// =====================================================================
// 3D geometry: derive the six face turns from rotations.
// Axes: x is R+, y is U+, z is F+. A clockwise quarter turn of a face is a
// -90 degree rotation about that face's outward axis (right-hand rule).
// =====================================================================

// Corner positions: URF UFL ULB UBR DFR DLF DBL DRB.
const CPOS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
// The three face directions of each corner, in the order the facelet string
// lists them (the U/D direction first). A corner's twist is the index of its
// U/D-coloured sticker in this list.
const CDIR = [
  [[0, 1, 0], [1, 0, 0], [0, 0, 1]],   // URF: U R F
  [[0, 1, 0], [0, 0, 1], [-1, 0, 0]],  // UFL: U F L
  [[0, 1, 0], [-1, 0, 0], [0, 0, -1]], // ULB: U L B
  [[0, 1, 0], [0, 0, -1], [1, 0, 0]],  // UBR: U B R
  [[0, -1, 0], [0, 0, 1], [1, 0, 0]],  // DFR: D F R
  [[0, -1, 0], [-1, 0, 0], [0, 0, 1]], // DLF: D L F
  [[0, -1, 0], [0, 0, -1], [-1, 0, 0]],// DBL: D B L
  [[0, -1, 0], [1, 0, 0], [0, 0, -1]], // DRB: D R B
];
// Direction of each corner's U/D-coloured sticker in the solved cube.
const CUD = [[0, 1, 0], [0, 1, 0], [0, 1, 0], [0, 1, 0], [0, -1, 0], [0, -1, 0], [0, -1, 0], [0, -1, 0]];

// Edge positions: UR UF UL UB DR DF DL DB FR FL BL BR.
const EPOS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
// Direction of each edge's primary-coloured sticker in the solved cube
// (U/D colour for the eight U/D edges, F/B colour for the four middle edges),
// and the axis that primary colour belongs to (1 = y, 2 = z).
const EPRI = [[0, 1, 0], [0, 1, 0], [0, 1, 0], [0, 1, 0], [0, -1, 0], [0, -1, 0], [0, -1, 0], [0, -1, 0], [0, 0, 1], [0, 0, 1], [0, 0, -1], [0, 0, -1]];
const EAXIS = [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2];

const rotYm = (v) => [-v[2], v[1], v[0]];   // -90 deg about +y
const rotYp = (v) => [v[2], v[1], -v[0]];   // +90 deg about +y
const rotXm = (v) => [v[0], v[2], -v[1]];   // -90 deg about +x
const rotXp = (v) => [v[0], -v[2], v[1]];   // +90 deg about +x
const rotZm = (v) => [v[1], -v[0], v[2]];   // -90 deg about +z
const rotZp = (v) => [-v[1], v[0], v[2]];   // +90 deg about +z

// The six faces in move order U R F D L B: which coordinate selects the
// layer, the layer's value, and the rotation a clockwise turn applies.
const FACEDEF = [
  { axis: 1, layer: 1, rot: rotYm },  // U
  { axis: 0, layer: 1, rot: rotXm },  // R
  { axis: 2, layer: 1, rot: rotZm },  // F
  { axis: 1, layer: -1, rot: rotYp }, // D
  { axis: 0, layer: -1, rot: rotXp }, // L
  { axis: 2, layer: -1, rot: rotZp }, // B
];

const key3 = (v) => v[0] + ',' + v[1] + ',' + v[2];
const same3 = (a, b) => a[0] === b[0] && a[1] === b[1] && a[2] === b[2];

// A quarter turn as cubie maps. For destination position j: src[j] is the
// position the cubie there came from, and dco[j] / deo[j] is the orientation
// change of that cubie (twist mod 3 / flip mod 2). Applying the turn:
//   newCp[j] = cp[src[j]];  newCo[j] = (co[src[j]] + dco[j]) % 3
//   newEp[j] = ep[src[j]];  newEo[j] = (eo[src[j]] + deo[j]) % 2
function quarterTurn(face) {
  const { axis, layer, rot } = FACEDEF[face];
  const cIndex = new Map(CPOS.map((p, i) => [key3(p), i]));
  const eIndex = new Map(EPOS.map((p, i) => [key3(p), i]));
  const srcC = new Array(8), dco = new Array(8).fill(0);
  const srcE = new Array(12), deo = new Array(12).fill(0);
  for (let i = 0; i < 8; i++) {
    const p = CPOS[i];
    if (p[axis] === layer) {
      const q = rot(p);
      const j = cIndex.get(key3(q));
      srcC[j] = i;
      const v = rot(CUD[i]);
      dco[j] = CDIR[j].findIndex((d) => same3(d, v));
    } else srcC[i] = i;
  }
  for (let i = 0; i < 12; i++) {
    const p = EPOS[i];
    if (p[axis] === layer) {
      const q = rot(p);
      const j = eIndex.get(key3(q));
      srcE[j] = i;
      // The flip is read at the destination: the cubie's primary-coloured
      // sticker (EPRI[i]) must land on the destination position's primary
      // face (U/D for positions 0..7, F/B for the middle positions 8..11).
      const v = rot(EPRI[i]);
      deo[j] = Math.abs(v[EAXIS[j]]) === 1 ? 0 : 1;
    } else srcE[i] = i;
  }
  return { srcC, dco, srcE, deo };
}

// Compose two quarter-turn-style maps: apply a, then b.
function composeMove(a, b) {
  const srcC = new Array(8), dco = new Array(8);
  const srcE = new Array(12), deo = new Array(12);
  for (let j = 0; j < 8; j++) {
    const m = b.srcC[j];
    srcC[j] = a.srcC[m];
    dco[j] = (a.dco[m] + b.dco[j]) % 3;
  }
  for (let j = 0; j < 12; j++) {
    const m = b.srcE[j];
    srcE[j] = a.srcE[m];
    deo[j] = (a.deo[m] + b.deo[j]) % 2;
  }
  return { srcC, dco, srcE, deo };
}

// The 18 moves: move m = face * 3 + power (0 quarter, 1 half, 2 counter).
const FACES = 'URFDLB';
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const q = quarterTurn(f);
  MOVES.push(q, composeMove(q, q), composeMove(composeMove(q, q), q));
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// =====================================================================
// Facelet strings (Kociemba's order: faces U R F D L B, nine facelets
// each, read row by row as the face is seen from outside with U up).
// The facelet index of a sticker follows from its cubie position and its
// outward normal; the row/column rules are the standard ones.
// =====================================================================

// Colour triples of each cubie in its home position's direction order.
const CORNER_COLORS = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLORS = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function faceletIndex(pos, normal) {
  const [x, y, z] = pos;
  if (normal[1] === 1) return 0 * 9 + (z + 1) * 3 + (x + 1);       // U
  if (normal[1] === -1) return 3 * 9 + (1 - z) * 3 + (x + 1);      // D
  if (normal[0] === 1) return 1 * 9 + (1 - y) * 3 + (1 - z);       // R
  if (normal[0] === -1) return 4 * 9 + (1 - y) * 3 + (z + 1);      // L
  if (normal[2] === 1) return 2 * 9 + (1 - y) * 3 + (x + 1);       // F
  return 5 * 9 + (1 - y) * 3 + (1 - x);                            // B
}
// Facelet indices of each corner (3) and edge (2), primary direction first.
const CORNER_FACELET = CPOS.map((p, i) => CDIR[i].map((d) => faceletIndex(p, d)));
const EDGE_FACELET = EPOS.map((p, i) => {
  const dirs = [];
  if (i < 8) dirs.push(EPRI[i]); // U/D edges: primary then the other face
  else dirs.push(EPRI[i]);
  // the second direction: the other non-zero coordinate of the position
  for (let a = 0; a < 3; a++) {
    if (p[a] !== 0 && !(EPRI[i][a] !== 0)) {
      const d = [0, 0, 0];
      d[a] = p[a];
      dirs.push(d);
    }
  }
  return dirs.map((d) => faceletIndex(p, d));
});

// A cube state: cp/co (8 corners), ep/eo (12 edges).
function solvedState() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function applyMove(st, m) {
  const mv = MOVES[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let j = 0; j < 8; j++) { cp[j] = st.cp[mv.srcC[j]]; co[j] = (st.co[mv.srcC[j]] + mv.dco[j]) % 3; }
  for (let j = 0; j < 12; j++) { ep[j] = st.ep[mv.srcE[j]]; eo[j] = (st.eo[mv.srcE[j]] + mv.deo[j]) % 2; }
  return { cp, co, ep, eo };
}
function isSolved(st) {
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}
function toFacelets(st) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + st.co[i]) % 3]] = CORNER_COLORS[st.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + st.eo[i]) % 2]] = EDGE_COLORS[st.ep[i]][n];
  return out.join('');
}
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const st = solvedState();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLORS.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === c1 && cc[2] === c2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    st.cp[i] = j;
    st.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLORS.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLORS.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    st.ep[i] = j;
    st.eo[i] = o;
  }
  if (toFacelets(st) !== s) return null;
  return st;
}

// =====================================================================
// Coordinates. A permutation coordinate tracks a subset of cubies among a
// set of positions: value = combinationRank * k! + lehmerCode, where the
// combination rank is the colex rank of the positions holding the tracked
// cubies and the Lehmer code is their order.
// =====================================================================
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([]);
  for (let k = 0; k <= 12; k++) CNK[n].push(k === 0 ? 1 : n < k ? 0 : k > n - k ? CNK[n][n - k] : (CNK[n - 1][k - 1] + CNK[n - 1][k]));
}

// Colex rank of the sorted positions p[0..k-1] among n positions.
function comboRank(positions) {
  let r = 0;
  for (let i = 0; i < positions.length; i++) r += CNK[positions[i]][i + 1];
  return r;
}
function comboUnrank(rank, k, n) {
  const out = new Array(k);
  for (let i = k - 1; i >= 0; i--) {
    let p = i;
    while (p + 1 < n && CNK[p + 1][i + 1] <= rank) p++;
    out[i] = p;
    rank -= CNK[p][i + 1];
  }
  return out;
}
// Lehmer code of `seq` (a permutation of `sorted`), and its inverse.
function lehmerCode(seq, sorted) {
  const rest = sorted.slice();
  let code = 0;
  for (let i = 0; i < seq.length; i++) {
    const idx = rest.indexOf(seq[i]);
    code = code * (seq.length - i) + idx;
    rest.splice(idx, 1);
  }
  return code;
}
function lehmerDecode(code, sorted) {
  const rest = sorted.slice();
  const out = new Array(sorted.length);
  for (let i = sorted.length - 1; i >= 0; i--) {
    const f = FACT[i];
    const idx = (code / f) | 0;
    code %= f;
    out[sorted.length - 1 - i] = rest.splice(idx, 1)[0];
  }
  return out;
}

// Coordinate of the tracked cubies in `slots` (slots[i] = cubie at position
// i, positions 0..n-1). `tracked` is the sorted list of tracked cubie ids.
function coordOf(slots, tracked) {
  const n = slots.length;
  const k = tracked.length;
  const positions = [];
  const seq = [];
  for (let i = 0; i < n; i++) {
    if (tracked.includes(slots[i])) { positions.push(i); seq.push(slots[i]); }
  }
  return comboRank(positions) * FACT[k] + lehmerCode(seq, tracked);
}
// Fill `slots` (length n) from a coordinate value: tracked cubies go to the
// positions the combination rank picks, in the Lehmer order; the rest fill
// the remaining positions in increasing order.
function coordSet(n, tracked, value) {
  const k = tracked.length;
  const combo = (value / FACT[k]) | 0;
  const code = value % FACT[k];
  const positions = comboUnrank(combo, k, n);
  const seq = lehmerDecode(code, tracked);
  const slots = new Array(n).fill(-1);
  const untracked = [];
  for (let i = 0; i < n; i++) if (!tracked.includes(i)) untracked.push(i);
  for (let i = 0; i < k; i++) slots[positions[i]] = seq[i];
  let u = 0;
  for (let i = 0; i < n; i++) if (slots[i] === -1) slots[i] = untracked[u++];
  return slots;
}

const twistCoord = (st) => {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + st.co[i];
  return v;
};
const flipCoord = (st) => {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + st.eo[i];
  return v;
};
const cornerParity = (st) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (st.cp[j] > st.cp[i]) s++;
  return s % 2;
};

// Coordinate sizes.
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_FRTOBR = 11880;
const N_URFTODLF = 20160, N_URTODF = 20160;
const TRACK_CORNERS_6 = [0, 1, 2, 3, 4, 5];
const TRACK_EDGES_6 = [0, 1, 2, 3, 4, 5];
const TRACK_SLICE = [8, 9, 10, 11];
// Solved values: twist 0, flip 0, slice 494 (colex rank of positions 8..11),
// FRtoBR 494*24, URFtoDLF 0, URtoDF 0.
const SLICE_SOLVED = comboRank([8, 9, 10, 11]);

// =====================================================================
// Move tables and pruning tables, built once by BFS.
// =====================================================================
const PHASE2_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const IN_PHASE2 = new Uint8Array(18);
for (const m of PHASE2_MOVES) IN_PHASE2[m] = 1;
// Moves allowed after a move of face f (no face twice running, and opposite
// faces only in the order U D, R L, F B). Index 6 = no previous move.
const NEXT1 = [];
const NEXT2 = [];
for (let last = 0; last < 7; last++) {
  const a = [], b = [];
  for (let f = 0; f < 6; f++) {
    if (last === 6 || (f !== last && f !== last - 3)) {
      for (let p = 0; p < 3; p++) a.push(f * 3 + p);
    }
  }
  for (const m of PHASE2_MOVES) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) b.push(m);
  }
  NEXT1.push(Int8Array.from(a));
  NEXT2.push(Int8Array.from(b));
}

let T = null;

function buildMoveTables() {
  const t = {};
  // Twist and flip: set the orientation, apply the move, read it back.
  t.twist = new Int32Array(N_TWIST * 18);
  t.flip = new Int32Array(N_FLIP * 18);
  for (let v = 0; v < N_TWIST; v++) {
    const st = solvedState();
    let x = v;
    let parity = 0;
    for (let i = 6; i >= 0; i--) { st.co[i] = x % 3; parity += st.co[i]; x = (x / 3) | 0; }
    st.co[7] = (3 - (parity % 3)) % 3;
    for (let m = 0; m < 18; m++) t.twist[v * 18 + m] = twistCoord(applyMove(st, m));
  }
  for (let v = 0; v < N_FLIP; v++) {
    const st = solvedState();
    let x = v;
    let parity = 0;
    for (let i = 10; i >= 0; i--) { st.eo[i] = x % 2; parity += st.eo[i]; x = (x / 2) | 0; }
    st.eo[11] = (2 - (parity % 2)) % 2;
    for (let m = 0; m < 18; m++) t.flip[v * 18 + m] = flipCoord(applyMove(st, m));
  }
  // FRtoBR (slice edges among all 12 positions) over all 18 moves.
  t.frtobr = new Int32Array(N_FRTOBR * 18);
  for (let v = 0; v < N_FRTOBR; v++) {
    const st = solvedState();
    st.ep = coordSet(12, TRACK_SLICE, v);
    for (let m = 0; m < 18; m++) t.frtobr[v * 18 + m] = coordOf(applyMove(st, m).ep, TRACK_SLICE);
  }
  // URFtoDLF (corners 0..5 among 8) over all 18 moves.
  t.urftodlf = new Int32Array(N_URFTODLF * 18);
  for (let v = 0; v < N_URFTODLF; v++) {
    const st = solvedState();
    st.cp = coordSet(8, TRACK_CORNERS_6, v);
    for (let m = 0; m < 18; m++) t.urftodlf[v * 18 + m] = coordOf(applyMove(st, m).cp, TRACK_CORNERS_6);
  }
  // URtoDF (edges 0..5 among the 8 U/D positions) over the 10 phase-2 moves
  // only: it is only ever read for a cube already in the phase-2 subgroup.
  t.urtodf2 = new Int32Array(N_URTODF * 10);
  for (let v = 0; v < N_URTODF; v++) {
    const st = solvedState();
    const sub = coordSet(8, TRACK_EDGES_6, v);
    st.ep = sub.concat([8, 9, 10, 11]);
    for (let k = 0; k < 10; k++) t.urtodf2[v * 10 + k] = coordOf(applyMove(st, PHASE2_MOVES[k]).ep.slice(0, 8), TRACK_EDGES_6);
  }
  // Phase-2 move table for URFtoDLF (10 moves).
  t.urftodlf2 = new Int32Array(N_URFTODLF * 10);
  for (let v = 0; v < N_URFTODLF; v++) {
    for (let k = 0; k < 10; k++) t.urftodlf2[v * 10 + k] = t.urftodlf[v * 18 + PHASE2_MOVES[k]];
  }
  // Slice move table (495 x 18), from the FRtoBR table's perm-0 rows.
  t.slice = new Int16Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    for (let m = 0; m < 18; m++) t.slice[s * 18 + m] = (t.frtobr[(s * 24) * 18 + m] / 24) | 0;
  }
  // Phase-2 slice table (24 x 10): the slice edges stay in the slice, so
  // only their permutation (the low part of FRtoBR) changes.
  t.slice2 = new Uint8Array(24 * 10);
  for (let b = 0; b < 24; b++) {
    for (let k = 0; k < 10; k++) t.slice2[b * 10 + k] = t.frtobr[(SLICE_SOLVED * 24 + b) * 18 + PHASE2_MOVES[k]] % 24;
  }
  return t;
}

// Breadth-first pruning table: dist[i] = moves from the solved index.
// `size` states, `moves` the move list, `next(i, m)` the transition.
function pruningTable(size, moves, next, solved) {
  const dist = new Uint8Array(size).fill(255);
  dist[solved] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = solved;
  while (head < tail) {
    const i = queue[head++];
    const d = dist[i];
    for (const m of moves) {
      const j = next(i, m);
      if (dist[j] === 255) {
        dist[j] = d + 1;
        queue[tail++] = j;
      }
    }
  }
  return dist;
}

function buildTables() {
  if (T) return T;
  const t = buildMoveTables();
  const all18 = Array.from({ length: 18 }, (_, m) => m);
  const p2idx = new Map(PHASE2_MOVES.map((m, k) => [m, k]));
  // Phase 1: (twist, slice) and (flip, slice). Index twist * 495 + slice.
  t.sliceTwist = pruningTable(N_TWIST * N_SLICE, all18, (i, m) => {
    const slice = i % N_SLICE;
    const twist = (i / N_SLICE) | 0;
    return t.twist[twist * 18 + m] * N_SLICE + t.slice[slice * 18 + m];
  }, SLICE_SOLVED);
  t.sliceFlip = pruningTable(N_FLIP * N_SLICE, all18, (i, m) => {
    const slice = i % N_SLICE;
    const flip = (i / N_SLICE) | 0;
    return t.flip[flip * 18 + m] * N_SLICE + t.slice[slice * 18 + m];
  }, SLICE_SOLVED);
  // Phase 1, third leg: the exact distance in the (twist, flip) subspace.
  // Index twist * 2048 + flip. Tight loop: 4.48M states x 18 moves. This
  // table is what makes the phase-1 heuristic strong enough to reach
  // 19-move solutions within the node budget; it costs about a second to
  // build and a little speed in the search (one more large-table lookup per
  // node), which the shorter solutions more than repay.
  {
    const N_TF = N_TWIST * N_FLIP;
    const tf = new Uint8Array(N_TF).fill(255);
    tf[0] = 0;
    const queue = new Int32Array(N_TF);
    let head = 0, tail = 0;
    queue[tail++] = 0;
    const twT = t.twist, flT = t.flip;
    while (head < tail) {
      const i = queue[head++];
      const d = tf[i];
      const tw = (i / N_FLIP) | 0;
      const fl = i % N_FLIP;
      const twBase = tw * 18;
      const flBase = fl * 18;
      for (let m = 0; m < 18; m++) {
        const j = twT[twBase + m] * N_FLIP + flT[flBase + m];
        if (tf[j] === 255) { tf[j] = d + 1; queue[tail++] = j; }
      }
    }
    t.twistFlip = tf;
  }
  // Phase 2: (slice2, coord, parity). Index (slice2 * 20160 + coord) * 2 + parity.
  const p2next = (coordTable) => (i, m) => {
    const k = p2idx.get(m);
    const parity = i % 2;
    const coord = ((i / 2) | 0) % N_URFTODLF;
    const slice2 = ((i / 2 / N_URFTODLF) | 0);
    const np = parity ^ (m % 3 === 1 ? 0 : 1); // quarter turns flip corner parity
    return (t.slice2[slice2 * 10 + k] * N_URFTODLF + coordTable[coord * 10 + k]) * 2 + np;
  };
  t.sliceURFtoDLFParity = pruningTable(24 * N_URFTODLF * 2, PHASE2_MOVES, p2next(t.urftodlf2), 0);
  t.sliceURtoDFParity = pruningTable(24 * N_URTODF * 2, PHASE2_MOVES, p2next(t.urtodf2), 0);
  T = t;
  return t;
}

// =====================================================================
// The search.
// =====================================================================

// Solve one cube. `budget` is a node budget (shared counter `spent`).
// Returns the move list, or null when the budget ran out first.
function solveCube(st0, budget, shared) {
  const t = T;
  const flip0 = flipCoord(st0);
  const twist0 = twistCoord(st0);
  const frtobr0 = coordOf(st0.ep, TRACK_SLICE);
  const slice0 = (frtobr0 / 24) | 0;

  const path = new Int8Array(64);
  let best = null;
  let bestLen = 23; // one past the 22-move cap
  let stop = false;

  const dist1 = (flip, twist, slice) => {
    const a = t.sliceFlip[flip * N_SLICE + slice];
    const b = t.sliceTwist[twist * N_SLICE + slice];
    const c = t.twistFlip[twist * N_FLIP + flip];
    return a > b ? (a > c ? a : c) : (b > c ? b : c);
  };
  const dist2 = (urtodf, urftodlf, slice2, parity) =>
    Math.max(
      t.sliceURtoDFParity[(slice2 * N_URTODF + urtodf) * 2 + parity],
      t.sliceURFtoDLFParity[(slice2 * N_URFTODLF + urftodlf) * 2 + parity],
    );
  // Phase-2 move number -> its index in PHASE2_MOVES (hot path: no indexOf).
  const p2idx = new Int8Array(18).fill(-1);
  for (let k = 0; k < 10; k++) p2idx[PHASE2_MOVES[k]] = k;

  // Phase 2: exact depth `togo`, from the phase-2 coordinates. `last` is the
  // previous move's face (6 = none). Returns true when solved.
  function phase2(depth, togo, urtodf, urftodlf, slice2, parity, last) {
    if (++shared.spent > budget) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, slice2, parity) === 0;
    if (dist2(urtodf, urftodlf, slice2, parity) > togo) return false;
    const next = NEXT2[last];
    for (let i = 0; i < next.length; i++) {
      const m = next[i];
      const k = p2idx[m];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1,
        t.urtodf2[urtodf * 10 + k], t.urftodlf2[urftodlf * 10 + k],
        t.slice2[slice2 * 10 + k], parity ^ (m % 3 === 1 ? 0 : 1), (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  // Try phase 2 from a phase-1 leaf at depth d1. `d2cap` bounds the phase-2
  // depth while no solution has been found yet.
  function startPhase2(d1) {
    // Replay the phase-1 path to get the phase-2 coordinates.
    let st = st0;
    for (let i = 0; i < d1; i++) st = applyMove(st, path[i]);
    const urftodlf = coordOf(st.cp, TRACK_CORNERS_6);
    const frtobr = coordOf(st.ep, TRACK_SLICE);
    const slice2 = frtobr % 24;
    const urtodf = coordOf(st.ep.slice(0, 8), TRACK_EDGES_6);
    const parity = cornerParity(st);
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, slice2, parity);
    const d2cap = best === null ? 13 : bestLen - 1 - d1;
    for (let d2 = d2min; d2 <= d2cap; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, slice2, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++shared.spent > budget) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_PHASE2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let i = 0; i < next.length; i++) {
      const m = next[i];
      path[depth] = m;
      phase1(depth + 1, togo - 1,
        t.flip[flip * 18 + m], t.twist[twist * 18 + m],
        t.slice[slice * 18 + m], (m / 3) | 0);
      if (stop) return;
    }
  }

  // Phase-1 depth grows from 0; every leaf tries phase 2 within the moves
  // left under the best length found so far, so solutions only get shorter.
  for (let d1 = 0; d1 < bestLen && !stop; d1++) {
    phase1(0, d1, flip0, twist0, slice0, 6);
  }
  return { moves: best, hitBudget: stop };
}

// =====================================================================
// Driver.
// =====================================================================
const TOTAL_NODES = 120000000;  // whole-run node budget (deterministic)
const FIRST_PASS = 10000000;    // per-cube budget for the first pass

function main() {
  buildTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const cubes = [];
  for (const id of ids) {
    const st = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    cubes.push({ id, st });
  }
  const shared = { spent: 0 };
  const sols = new Array(cubes.length).fill(null);
  const lens = new Array(cubes.length).fill(99);
  const depth = new Array(cubes.length).fill(0); // search depth reached per cube
  const done = new Array(cubes.length).fill(false);

  // First pass: every cube gets the same budget in a single call. That is
  // enough to find a solution for every cube (a first solution costs well
  // under a million nodes) and to shorten it substantially.
  for (let i = 0; i < cubes.length; i++) {
    if (!cubes[i].st) continue;
    const before = shared.spent;
    const r = solveCube(cubes[i].st, shared.spent + FIRST_PASS, shared);
    depth[i] = shared.spent - before;
    if (r.moves) { sols[i] = r.moves; lens[i] = r.moves.length; }
    if (!r.hitBudget) done[i] = true; // search complete: nothing shorter exists
  }
  // Second pass: while budget is left, re-run the worst cube (longest
  // solution, unsolved first) with twice its previous search depth. A
  // re-run replays the earlier search deterministically, so the call's work
  // must exceed the depth already reached for any new node to be explored.
  while (shared.spent < TOTAL_NODES) {
    let worst = -1;
    for (let i = 0; i < cubes.length; i++) {
      if (!cubes[i].st || done[i]) continue;
      if (worst < 0 || lens[i] > lens[worst]) worst = i;
    }
    if (worst < 0 || lens[worst] <= 17) break;
    const w = Math.min(2 * depth[worst], TOTAL_NODES - shared.spent);
    if (w <= depth[worst]) break;
    const before = shared.spent;
    const r = solveCube(cubes[worst].st, shared.spent + w, shared);
    depth[worst] = shared.spent - before;
    if (r.moves && r.moves.length < lens[worst]) { sols[worst] = r.moves; lens[worst] = r.moves.length; }
    if (!r.hitBudget) done[worst] = true;
  }
  for (let i = 0; i < cubes.length; i++) {
    mkdirSync(join(O, cubes[i].id), { recursive: true });
    writeFileSync(join(O, cubes[i].id, 'solution.txt'), (sols[i] ?? []).map(moveName).join(' ') + '\n');
  }
}

if (process.argv[1] && process.argv[1].endsWith('main.ts')) main();

export { buildTables, solveCube, fromFacelets, toFacelets, applyMove, solvedState, isSolved, quarterTurn, MOVES, moveName, coordOf, coordSet, twistCoord, flipCoord, cornerParity, SLICE_SOLVED, T as tables };
