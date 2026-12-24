//! The sources that are held in several forms, for any attempts and kits of a batch.
use crate::Profile;
use frazil::draw::Modulus;
use frazil::draw::OverRing;
use frazil::items::in_slot;
use frazil::profile::CIRCLE;
use frazil::profile::PLACES;
use frazil::sources;
use frazil::sources::OverP;
use frazil::sources::OverQ;
use mldsa::Q;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::gr;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::large;
use seed_engine::pieces::Pieces;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The sets whose products are added before a reduction.
const SPAN: usize = if cfg!(any(test, feature = "lab")) { 2 } else { MOST };
const MOST: usize = 1 << 14;
const _: () = assert!((MOST as u64) < u64::MAX / (Q as u64 * Q as u64) && MOST < 1 << (64 - 17 - 25 - 1));
#[cfg(not(lean))]
const _: () = assert!(SPAN >= 1 && SPAN <= MOST);
/// Coefficients of u, the bits of its ring, and those of the low halves of factors.
const N: usize = 256;
const BITS: usize = 17;
const HALF: usize = 25;

/// The points of the sources of an attempt.
#[derive(Default)]
pub struct OfAttempt {
    /// mu at 0, by place.
    pub mask: Vec<u32>,
    /// mu in its lanes, by place.
    pub lanes: Vec<u32>,
    /// The planes of r, modulo 2^17.
    pub r: Vec<u64>,
    /// The second form of r, modulo P.
    pub u: Vec<u64>,
}

impl Drop for OfAttempt {
    fn drop(&mut self) {
        self.mask.zeroize();
        self.lanes.zeroize();
        self.r.zeroize();
        self.u.zeroize();
    }
}

/// The points of the mask of a kit modulo P, and of its scaled form modulo 2^32, by plane.
#[derive(Clone, Copy, Default)]
pub struct OfKit {
    /// The mask.
    pub mask: u64,
    /// The scaled form.
    pub scaled: [u32; 8],
}

impl Zeroize for OfKit {
    fn zeroize(&mut self) {
        self.mask.zeroize();
        self.scaled.zeroize();
    }
}

/// The weights of one set.
struct Weights {
    ring: [u32; 8],
    /// At 0, and then in each lane.
    q: [u32; 16],
    p: u64,
    /// The halves of the factors of the second form of r.
    halves: [u64; 4],
}

/// The sums of one attempt.
struct Sums {
    /// mu at 0 and in lanes, both lane by lane.
    mask: Vec<u64>,
    lanes: Vec<u64>,
    ring: Vec<u32>,
    low: Vec<u64>,
    high: Vec<u64>,
}

impl Drop for Sums {
    fn drop(&mut self) {
        self.mask.zeroize();
        self.lanes.zeroize();
        self.ring.zeroize();
        self.low.zeroize();
        self.high.zeroize();
    }
}

/// The sums of the kits of one slot.
struct Kits {
    masks: Vec<u128>,
    scaled: Vec<[u32; 8]>,
}

impl Drop for Kits {
    fn drop(&mut self) {
        self.masks.zeroize();
        self.scaled.zeroize();
    }
}

/// The sums of one slot, and the words of one set.
struct Slot {
    over: OverRing,
    /// The places of its attempts and kits among those that are asked for.
    these: Vec<usize>,
    those: Vec<usize>,
    sums: Vec<Sums>,
    kits: Kits,
    runs: Vec<(usize, usize)>,
    words: Vec<u64>,
}

impl Drop for Slot {
    fn drop(&mut self) {
        self.words.zeroize();
    }
}

/// What all slots share.
struct Task {
    lanes: usize,
    pieces: Pieces,
    m: Modulus,
    q: Vec<OverQ>,
    p: OverP,
    x: Vec<[u32; 2]>,
}

impl Drop for Task {
    fn drop(&mut self) {
        self.x.zeroize();
    }
}

/// The numbers of four bytes in some words.
#[inline(always)]
fn split(words: &[u64], mask: u32, out: &mut [[u32; 2]]) {
    let out = &mut out[..words.len()];
    for i in 0..words.len() {
        out[i] = [words[i] as u32 & mask, (words[i] >> 32) as u32 & mask];
    }
}

/// Whether one of the numbers of 23 bits is q or more, in the top bit.
#[inline(always)]
fn above_q(x: &[u32]) -> u32 {
    let mut over = 0;
    for i in 0..x.len() {
        over |= (Q - 1).wrapping_sub(x[i]);
    }
    over
}

/// Puts spares in the place of the numbers from q on. The first one is the string with this number.
fn spare_q(pieces: &Pieces, at: usize, string: usize, x: &mut [[u32; 2]]) {
    for i in 0..2 * x.len() {
        if ct::open(x[i / 2][i % 2] >= Q) {
            x[i / 2][i % 2] = pieces.spare(at, string + i);
        }
    }
}

/// The same, where a group of 64 numbers needs it.
#[inline(always)]
fn mend_q(pieces: &Pieces, at: usize, string: usize, x: &mut [[u32; 2]]) {
    for g in 0..x.len() / 32 {
        if ct::open(above_q(x[32 * g..32 * (g + 1)].as_flattened()) >> 31) == 1 {
            spare_q(pieces, at, string + 64 * g, &mut x[32 * g..32 * (g + 1)]);
        }
    }
}

#[inline(always)]
fn add_scaled(sums: &mut [u64], x: &[u32], weight: u32) {
    for i in 0..x.len() {
        sums[i] = sums[i].wrapping_add((x[i] as u64).wrapping_mul(weight as u64));
    }
}

/// Adds each lane times its weight, in the place of the lane.
#[inline(always)]
fn add_lanes(sums: &mut [u64], x: &[u32], lanes: usize, weights: &[u32; 16]) {
    let mut from = 0;
    for s in 0..lanes {
        let len = in_slot(PLACES[0], lanes, s);
        add_scaled(&mut sums[from..], &x[from..from + len], weights[1 + s]);
        from += len;
    }
}

#[inline(always)]
fn add_plane(plane: &mut [u32], x: &[u32], weight: u32) {
    for i in 0..plane.len() {
        plane[i] = plane[i].wrapping_add(x[i].wrapping_mul(weight));
    }
}

/// Adds the pieces of r to the m planes.
#[inline(always)]
fn add_planes(planes: &mut [u32], x: &[u32], m: usize, weights: &[u32; 8]) {
    for c in 0..m {
        add_plane(&mut planes[N * c..N * (c + 1)], x, weights[c]);
    }
}

/// Adds the pieces P r / 2^n, rounded.
#[inline(always)]
fn add_rounded(low: &mut [u64], high: &mut [u64], x: &[u32], n: usize, h: &[u64; 4]) {
    let mask = gr::mask(n);
    let rest = large::P & mask;
    for i in 0..N {
        let r = x[i] as u64 & mask;
        let t = (r.wrapping_mul(rest).wrapping_add(1 << (n - 1)) >> n) as u32 as u64;
        low[i] = low[i].wrapping_add(r.wrapping_mul(h[0])).wrapping_add(t.wrapping_mul(h[2]));
        high[i] = high[i].wrapping_add(r.wrapping_mul(h[1])).wrapping_add(t.wrapping_mul(h[3]));
    }
}

/// A value under a modulus from a string, and its scaled piece on the coin from a second string.
#[inline(always)]
fn scale(from: &Modulus, x: u64, coin: u64) -> (u64, u64) {
    let (value, coin) = (from.divide(x as u128).1, from.divide(coin as u128).1);
    (value, from.divide(((value as u128) << CIRCLE).wrapping_add(coin as u128)).0)
}

fn fold_q(sums: &mut [u64]) {
    for i in 0..sums.len() {
        sums[i] = fq::reduce_word(sums[i]) as u64;
    }
}

fn fold_halves(m: &Modulus, half: usize, low: &mut [u64], high: &mut [u64]) {
    for i in 0..N {
        let both = ((high[i] as u128) << half).wrapping_add(low[i] as u128);
        (low[i], high[i]) = (m.reduce(both), 0);
    }
}

/// From sums that lie lane by lane to values by place.
fn by_place(lanes: usize, sums: &[u64]) -> Vec<u32> {
    let (mut out, mut from) = (vec![0; PLACES[0]], 0);
    for s in 0..lanes {
        let len = in_slot(PLACES[0], lanes, s);
        for t in 0..len {
            out[lanes * t + s] = sums[from + t] as u32;
        }
        from += len;
    }
    out
}

/// The planes of r modulo 2^17.
fn cut(ring: &[u32]) -> Vec<u64> {
    let mut out = vec![0; ring.len()];
    for i in 0..ring.len() {
        out[i] = ring[i] as u64 & gr::mask(BITS);
    }
    out
}

/// The places in a list of indices of those that lie in a slot.
fn here(indices: &[usize], slots: usize, slot: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..indices.len() {
        if indices[i] % slots == slot {
            out.push(i);
        }
    }
    out
}

impl Sums {
    fn new(m: usize) -> Sums {
        let (mask, lanes) = (vec![0; PLACES[0]], vec![0; PLACES[0]]);
        Sums { mask, lanes, ring: vec![0; m * N], low: vec![0; N], high: vec![0; N] }
    }
}

impl Slot {
    fn new(keys: &Keys, (slots, slot): (usize, usize), attempts: &[usize], kits: &[usize]) -> Slot {
        let (these, those) = (here(attempts, slots, slot), here(kits, slots, slot));
        let (mut sums, mut runs) = (Vec::with_capacity(these.len()), Vec::new());
        for i in 0..these.len() {
            sums.push(Sums::new(keys.terms.small().m));
            runs.push((sources::attempt(attempts[these[i]]), sources::R_COIN));
        }
        for i in 0..those.len() {
            runs.push((sources::kit(kits[those[i]]), 1));
        }
        let words = vec![0; 2 * (sources::R_COIN * these.len() + those.len())];
        let kits = Kits { masks: vec![0; those.len()], scaled: vec![[0; 8]; those.len()] };
        Slot { over: OverRing::new(keys, slot), these, those, sums, kits, runs, words }
    }
}

impl Task {
    fn new(keys: &Keys, p: &Profile, rid: &Digest) -> Task {
        let (pieces, mut q) = (Pieces::new(keys, &sources::name(rid)), Vec::new());
        assert!(p.lanes() < 16);
        for s in 0..p.lanes() + 1 {
            q.push(OverQ::new(keys, s));
        }
        let (m, x) = (Modulus::new(large::P), vec![[0; 2]; PLACES[0] / 2]);
        Task { lanes: p.lanes(), pieces, m, q, p: OverP::new(keys), x }
    }

    /// The first count weights modulo q.
    #[inline(always)]
    fn q(&self, set: Set, count: usize) -> [u32; 16] {
        let mut out = [0; 16];
        for s in 0..count {
            out[s] = self.q[s].of(set);
        }
        out
    }

    /// The weights of a set, with count of them modulo q.
    #[inline(always)]
    fn weights(&self, ring: &OverRing, set: Set, count: usize) -> Weights {
        let (p, mask) = (self.p.of(set), gr::mask(HALF));
        let whole = large::mul(p, large::P >> BITS);
        let halves = [whole & mask, whole >> HALF, p & mask, p >> HALF];
        Weights { ring: ring.of(set), q: self.q(set, count), p, halves }
    }

    fn add_mu(&mut self, (at, block): (usize, usize), words: &[u64], w: &Weights, sums: &mut Sums) {
        split(words, (1 << 23) - 1, &mut self.x);
        mend_q(&self.pieces, at, 4 * block, &mut self.x);
        add_scaled(&mut sums.mask, self.x.as_flattened(), w.q[0]);
        add_lanes(&mut sums.lanes, self.x.as_flattened(), self.lanes, &w.q);
    }

    fn add_r(&mut self, words: &[u64], w: &Weights, sums: &mut Sums) {
        split(words, u32::MAX, &mut self.x);
        let (x, m) = (self.x.as_flattened(), sums.ring.len() / N);
        add_planes(&mut sums.ring, &x[..N], m, &w.ring);
        add_rounded(&mut sums.low[..N], &mut sums.high[..N], &x[..N], BITS, &w.halves);
    }

    /// Adds all pieces of an attempt.
    fn add_attempt(&mut self, (at, block): (usize, usize), words: &[u64], w: &Weights, sums: &mut Sums) {
        self.add_mu((at, block), &words[..2 * sources::R], w, sums);
        self.add_r(&words[2 * sources::R..], w, sums);
        if (at + 1).is_multiple_of(SPAN) {
            self.fold(sums);
        }
    }

    fn add_kit(&self, (at, block): (usize, usize), pair: &mut [u64], w: &Weights, kits: &mut Kits, i: usize) {
        sources::mend(&self.pieces, at, block, pair, self.m.room);
        let (value, piece) = scale(&self.m, pair[0], pair[1]);
        kits.masks[i] = kits.masks[i].wrapping_add((value as u128).wrapping_mul(w.p as u128));
        let mut sum = kits.scaled[i];
        for c in 0..8 {
            sum[c] = sum[c].wrapping_add(w.ring[c].wrapping_mul(piece as u32));
        }
        kits.scaled[i] = sum;
    }

    /// Adds the pieces of set number at.
    fn add_set(&mut self, at: usize, slot: &mut Slot) {
        let (set, count) = (self.pieces.sets()[at], if slot.sums.is_empty() { 0 } else { self.lanes + 1 });
        let (w, each, first) = (self.weights(&slot.over, set, count), 2 * sources::R_COIN, slot.sums.len());
        self.pieces.read(at, &slot.runs, &mut slot.words);
        for i in 0..first {
            let words = &slot.words[each * i..each * (i + 1)];
            self.add_attempt((at, slot.runs[i].0), words, &w, &mut slot.sums[i]);
        }
        for i in 0..slot.those.len() {
            let (block, from) = (slot.runs[first + i].0, each * first + 2 * i);
            self.add_kit((at, block), &mut slot.words[from..from + 2], &w, &mut slot.kits, i);
        }
    }

    fn fold(&self, sums: &mut Sums) {
        fold_q(&mut sums.mask);
        fold_q(&mut sums.lanes);
        fold_halves(&self.m, HALF, &mut sums.low, &mut sums.high);
    }

    fn finish(&self, sums: &mut Sums) -> OfAttempt {
        self.fold(sums);
        let (mask, lanes) = (by_place(self.lanes, &sums.mask), by_place(self.lanes, &sums.lanes));
        OfAttempt { mask, lanes, r: cut(&sums.ring), u: sums.low.to_vec() }
    }

    /// Draws the items of a slot.
    fn slot(&mut self, slot: &mut Slot, attempts: &mut [OfAttempt], kits: &mut [OfKit]) {
        for at in 0..if slot.runs.is_empty() { 0 } else { self.pieces.sets().len() } {
            self.add_set(at, slot);
        }
        for i in 0..slot.these.len() {
            attempts[slot.these[i]] = self.finish(&mut slot.sums[i]);
        }
        for i in 0..slot.those.len() {
            kits[slot.those[i]] =
                OfKit { mask: self.m.reduce(slot.kits.masks[i]), scaled: slot.kits.scaled[i] };
        }
    }
}

/// The sources of these attempts and kits of the batch with this name and count of slots. Each slot reads the stream
/// of each seed once. The caller wipes the stack.
pub fn items(
    keys: &Keys,
    p: &Profile,
    (rid, slots): (&Digest, usize),
    attempts: &[usize],
    kits: &[usize],
) -> (Vec<OfAttempt>, Zeroizing<Vec<OfKit>>) {
    let (mut task, mut first) = (Task::new(keys, p, rid), Vec::with_capacity(attempts.len()));
    let mut second = Zeroizing::new(vec![OfKit::default(); kits.len()]);
    for _ in 0..attempts.len() {
        first.push(OfAttempt::default());
    }
    for s in 0..slots {
        let mut slot = Slot::new(keys, (slots, s), attempts, kits);
        task.slot(&mut slot, &mut first, &mut second);
    }
    (first, second)
}

/// For each place of the challenge that is not zero, the place and whether it is negative.
fn taps(c: &[i64]) -> Vec<(usize, bool)> {
    let mut places = Vec::with_capacity(49);
    for b in 0..256 {
        if c[b] != 0 {
            places.push((b, c[b] < 0));
        }
    }
    places
}

/// Adds coefficient k of the product of the challenge and a row.
#[inline(always)]
fn tapped(mut sum: u64, row: &[u32], k: usize, places: &[(usize, bool)]) -> u64 {
    for b in 0..places.len() {
        let (x, minus) = (row[(256 + k - places[b].0) % 256], places[b].1 != (k < places[b].0));
        sum = sum.wrapping_add(if minus { Q.wrapping_sub(x) } else { x } as u64);
    }
    sum
}

/// The points of mu + c s_1, place by place in their lanes, from those of mu and of s_1 in each lane.
pub fn response(lanes: &[Vec<u32>], c: &[i64], mu: &[u32]) -> Zeroizing<Vec<u32>> {
    let (places, mut out) = (taps(c), Zeroizing::new(vec![0; PLACES[0]]));
    for i in 0..PLACES[0] {
        let row = &lanes[i % lanes.len()][i - i % 256..][..256];
        out[i] = ring::reduce(tapped(mu[i] as u64, row, i % 256, &places));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use seed_engine::keys::{Long, Terms, deal};

    /// The largest strings modulo q under the largest weights, with a reduction after each full span of the library.
    #[test]
    fn long_spans_hold_the_largest_words() {
        let terms = Terms { n: 4, f: 1, holders: [0; 64], long: Long::Aes, slots: 2 };
        let (keys, p) = (deal(&terms, &[5; 64], &[1; 64]).unwrap().remove(0), Profile::robust(1).unwrap());
        let (mut task, mut sums, count) =
            (Task::new(&keys, &p, &[3; 64]), Sums::new(terms.small().m), 17 * MOST);
        let w = Weights { ring: [0; 8], q: [Q - 1; 16], p: large::P - 1, halves: [gr::mask(HALF); 4] };
        let mut words = vec![u64::MAX; 2 * sources::R_COIN];
        words[..2 * sources::R].fill((Q as u64 - 1) << 32 | (Q as u64 - 1));
        let mut once = Sums::new(terms.small().m);
        task.add_attempt((0, 0), &words, &w, &mut once);
        let once = task.finish(&mut once);
        for i in 1..=count {
            task.add_attempt((if i % MOST == 0 { SPAN - 1 } else { 0 }, 0), &words, &w, &mut sums);
        }
        let all = task.finish(&mut sums);
        assert!(all.mask.iter().chain(&all.lanes).all(|&x| x as usize == count % Q as usize));
        assert!((0..N).all(|i| all.u[i] == large::mul(count as u64, once.u[i]) && once.u[i] > 0));
    }
}
