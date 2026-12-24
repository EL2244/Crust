//! Candidates for the high bits, fit challenges, their scores and the pick. All values here are public.
use crate::Digest;
use crate::frame::h;
use crate::group::Group;
use crate::hash;
use crate::params::CELL;
use crate::params::Places;
use crate::params::Row;
use crate::spectrum::ROOTS;
use crate::spectrum::Sparse;
use crate::spectrum::Tables;
use mldsa::Poly;
use mldsa::Q;
use mldsa::SignedPoly;
use mldsa::ring::challenge_times;

/// The places that may move, the most that one candidate moves, and the cost of a move beside its rank.
const NEAR: usize = 16;
const MOVES: u32 = 5;
const MOVE: u32 = 3;

/// The set of ranks in which bit 15 - r of x stands for rank r, with its size and its cost.
fn ranks_of(x: u32) -> (u16, u32, u32) {
    let (mut set, mut size, mut cost) = (0u16, 0, 0);
    for r in 0..NEAR as u32 {
        let bit = (x >> (15 - r)) & 1;
        set |= (bit as u16) << r;
        size += bit;
        cost += bit * (r + MOVE);
    }
    (set, size, cost)
}
/// The sets of at most five ranks with their costs. Sets of one cost stand in the lexicographic order of their lists.
fn small_sets() -> Vec<(u16, u32)> {
    let mut out = Vec::new();
    for back in 0..1u32 << NEAR {
        let (set, size, cost) = ranks_of((1 << NEAR) - 1 - back);
        if size <= MOVES {
            out.push((set, cost));
        }
    }
    out
}
fn put_cost(all: &[(u16, u32)], cost: u32, out: &mut Vec<u16>) {
    for a in 0..all.len() {
        if all[a].1 == cost {
            out.push(all[a].0);
        }
    }
}
/// Moves: the first count sets of ranks, by cost and then by their lists, for count up to 6,885.
pub(crate) fn moves(count: usize) -> Vec<u16> {
    let (all, mut out, mut cost) = (small_sets(), Vec::new(), 0);
    while out.len() < count {
        put_cost(&all, cost, &mut out);
        cost += 1;
    }
    out.truncate(count);
    out
}

/// SampleInBall on 256 bytes, or None if they run out.
pub(crate) fn ball(ctilde: &[u8], tau: usize) -> Option<Poly> {
    let mut b = [0u8; 256];
    hash::shake256(ctilde, &mut b);
    let (mut c, mut n) = ([0u32; 256], 0);
    for t in 8..256 {
        let j = usize::from(b[t]);
        if n < tau && j <= 256 - tau + n {
            c[256 - tau + n] = c[j];
            c[j] = if (b[n / 8] >> (n % 8)) & 1 == 1 { Q - 1 } else { 1 };
            n += 1;
        }
    }
    if n == tau { Some(c) } else { None }
}
/// c', if the challenge has the constant term 1.
pub(crate) fn short(ctilde: &[u8], tau: usize) -> Option<Poly> {
    let mut c = ball(ctilde, tau)?;
    if c[0] != 1 {
        return None;
    }
    c[0] = 0;
    Some(c)
}
/// c' of a fit value, with its spectrum.
#[derive(Clone)]
pub(crate) struct Fit {
    pub c: Poly,
    pub spec: [u32; ROOTS],
}
/// The first filter, on the autocorrelation.
pub(crate) fn flat(row: &Row, auto: &[i32; ROOTS]) -> bool {
    let mut squares = 0i32;
    for j in 1..ROOTS {
        squares = squares.wrapping_add(auto[j].wrapping_mul(auto[j]));
    }
    squares as u32 <= row.squares
}
/// The second filter, on the spectrum.
pub(crate) fn low(row: &Row, spec: &[u32; ROOTS]) -> bool {
    let mut over = false;
    for t in 0..ROOTS {
        over |= spec[t] > row.peak;
    }
    !over
}
pub(crate) fn fit(row: &Row, tables: &Tables, ctilde: &[u8]) -> Option<Fit> {
    let c = short(ctilde, row.terms() + 1)?;
    let sparse = Sparse::of(&c);
    if !flat(row, &sparse.auto()) {
        return None;
    }
    let spec = sparse.spectrum(tables);
    if low(row, &spec) { Some(Fit { c, spec }) } else { None }
}

/// The half-width w of Tri, and 2^40 // w.
#[derive(Clone, Copy)]
pub(crate) struct Width {
    w: i64,
    inverse: u64,
}
impl Width {
    pub(crate) fn new(square: u64) -> Self {
        let w = square.isqrt();
        Self { w: w as i64, inverse: (1 << 40) / w }
    }
    fn of(row: &Row, b: u64) -> Self {
        Self::new(((6 * row.t as u64) << 40) / b)
    }
    /// Tri(w, G / 2 - |v|).
    pub(crate) fn tri(&self, v: i32) -> u32 {
        let d = i64::from(CELL / 2) - i64::from(v.unsigned_abs());
        let s = (((self.w - d).max(0).min(2 * self.w) as u64 * self.inverse) >> 32) as u32;
        if s <= 256 { s * s } else { (1 << 17) - (512 - s) * (512 - s) }
    }
}
/// The centred place of a in its cell.
pub(crate) fn centred(a: u32) -> i32 {
    ((a + CELL / 2 - 1) % CELL) as i32 - (CELL / 2 - 1) as i32
}

/// The high bits, the value and c' of a pick.
#[derive(Clone)]
pub(crate) struct Pick {
    pub w1: Vec<Poly>,
    pub ctilde: Vec<u8>,
    pub fit: Fit,
}
struct Candidate {
    /// The ranks of the places that it moves.
    n: u16,
    ctilde: Vec<u8>,
    fit: Fit,
}

/// Line 1: a, from S less the low pads, the sums of the pads of top bits, S' with the sums of its pads, the set and
/// the image of the offset.
pub(crate) fn point(
    row: &Row,
    base: &[u16],
    top: &[u8],
    sum: &[u16],
    fine: &[u16],
    places: &Places,
    o: &[u32],
) -> Vec<u32> {
    let (half, mut a) = (row.fine / 2, Vec::with_capacity(row.places()));
    for p in 0..row.places() {
        let l = row.steps(p);
        let k = (u32::from(base[p]) + 16 * l - l * u32::from(top[p])) % (16 * l);
        a.push(CELL / l * k + o[p]);
    }
    for i in 0..places.at.len() {
        let r = (u32::from(sum[i]) + 32 * row.fine - u32::from(fine[i]) + half) % row.fine;
        a[places.place(i)] += Q - 1 + row.fine_step() * r - row.fine_step() * half;
    }
    for p in 0..a.len() {
        a[p] %= Q - 1;
    }
    a
}
/// The entry of the set with the largest key that is not taken, the first at a tie.
fn largest(keys: &[u32]) -> usize {
    let mut best = 0;
    for i in 1..keys.len() {
        if keys[i] > keys[best] {
            best = i;
        }
    }
    best
}
/// Line 3. A key is odd until its place is taken.
fn near(x: &[i32], places: &Places) -> [usize; NEAR] {
    let (mut keys, mut out) = (Vec::with_capacity(places.at.len()), [0; NEAR]);
    for i in 0..places.at.len() {
        keys.push((2 * x[places.place(i)] - 1).unsigned_abs());
    }
    for a in 0..NEAR {
        let i = largest(&keys);
        out[a] = places.place(i);
        keys[i] = 0;
    }
    out
}
/// The high bits of the candidate that moves the ranks n, in place order.
fn moved(w1: &[u8], x: &[i32], near: &[usize; NEAR], n: u16) -> Vec<u8> {
    let mut out = w1.to_vec();
    for a in 0..NEAR {
        if (n >> a) & 1 == 1 {
            out[near[a]] = (out[near[a]] + if x[near[a]] > 0 { 1 } else { 15 }) & 15;
        }
    }
    out
}
fn value(mu: &Digest, w1: &[u8], len: usize) -> Vec<u8> {
    let (mut input, mut ctilde) = (Vec::with_capacity(64 + w1.len() / 2), vec![0u8; len]);
    input.extend_from_slice(mu);
    for p in 0..w1.len() / 2 {
        input.push(w1[2 * p] + 16 * w1[2 * p + 1]);
    }
    hash::shake256(&input, &mut ctilde);
    ctilde
}
/// Line 4: the first ng fit candidates, or fewer.
fn candidates(g: &Group, mu: &Digest, w1: &[u8], x: &[i32], near: &[usize; NEAR]) -> Vec<Candidate> {
    let (mut out, mut a) = (Vec::with_capacity(g.row.ng), 0);
    while a < g.moves.len() && out.len() < g.row.ng {
        let ctilde = value(mu, &moved(w1, x, near, g.moves[a]), g.row.tilde());
        if let Some(fit) = fit(&g.row, &g.tables, &ctilde) {
            out.push(Candidate { n: g.moves[a], ctilde, fit });
        }
        a += 1;
    }
    out
}
/// The width at each place.
fn widths(row: &Row, places: &Places) -> Vec<Width> {
    let mut out = vec![Width::of(row, row.ba); row.places()];
    let (wide, fine) = (Width::of(row, row.bw), Width::of(row, row.bb));
    for p in 0..256 {
        out[p] = wide;
    }
    for i in 0..places.at.len() {
        out[places.place(i)] = fine;
    }
    out
}
/// Line 5.
fn score(low: &[SignedPoly], widths: &[Width], x: &[i32], near: &[usize; NEAR], c: &Candidate) -> u32 {
    let (mut v, mut sum) = (x.to_vec(), 0);
    for a in 0..NEAR {
        if (c.n >> a) & 1 == 1 {
            v[near[a]] -= if x[near[a]] > 0 { CELL as i32 } else { -(CELL as i32) };
        }
    }
    for r in 0..low.len() {
        let shift = challenge_times(&c.fit.c, &low[r]);
        for i in 0..256 {
            sum += widths[256 * r + i].tri(v[256 * r + i] + shift[i]);
        }
    }
    sum
}
/// The integer of a digest mod k.
fn residue(b: &Digest, k: usize) -> usize {
    let mut out = 0;
    for back in 0..64 {
        out = (256 * out + usize::from(b[63 - back])) % k;
    }
    out
}
/// The number of entries before entry a in the order by score, then by place on the list.
fn rank(scores: &[u32], a: usize) -> usize {
    let mut count = 0;
    for b in 0..scores.len() {
        count += usize::from(scores[b] < scores[a] || (scores[b] == scores[a] && b < a));
    }
    count
}
fn ranked(scores: &[u32], u: usize) -> usize {
    let mut out = 0;
    for a in 0..scores.len() {
        if rank(scores, a) == u {
            out = a;
        }
    }
    out
}
fn rows(w1: &[u8]) -> Vec<Poly> {
    let mut out = vec![[0u32; 256]; w1.len() / 256];
    for p in 0..w1.len() {
        out[p / 256][p % 256] = u32::from(w1[p]);
    }
    out
}
/// The label of the pick of attempt j, under the view and all seeds sd'.
pub(crate) fn label(vw: &Digest, seeds: &[u8], j: usize) -> Digest {
    h(b"pick").part(vw).part(seeds).word(j as u16).public()
}
/// Lines 2 to 6 of Pick, or None if fewer than ng candidates are fit.
pub(crate) fn pick(g: &Group, mu: &Digest, label: &Digest, a: &[u32], places: &Places) -> Option<Pick> {
    let (mut w1, mut x) = (Vec::with_capacity(a.len()), Vec::with_capacity(a.len()));
    for p in 0..a.len() {
        w1.push(((a[p] + CELL / 2 - 1) / CELL % 16) as u8);
        x.push(centred(a[p]));
    }
    let near = near(&x, places);
    let found = candidates(g, mu, &w1, &x, &near);
    if found.len() < g.row.ng {
        return None;
    }
    let (widths, mut scores) = (widths(&g.row, places), Vec::with_capacity(found.len()));
    for b in 0..found.len() {
        scores.push(score(&g.low, &widths, &x, &near, &found[b]));
    }
    let c = &found[ranked(&scores, residue(label, g.row.nk))];
    Some(Pick { w1: rows(&moved(&w1, &x, &near, c.n)), ctilde: c.ctilde.clone(), fit: c.fit.clone() })
}

#[cfg(feature = "trial-rows")]
pub mod units;
