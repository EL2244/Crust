//! The sources of a batch that are held in several forms. Each slot reads the stream of each seed once.
#[cfg(feature = "whitened")]
mod whitened;

use crate::items::LABEL;
use crate::items::Order;
use crate::items::in_slot;
use crate::profile::CIRCLE;
use crate::profile::Form;
use crate::profile::GAMMA;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::rule;
use crate::sources;
use crate::sources::OverP;
use crate::sources::OverQ;
use mldsa::Q;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::gr;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::large;
use seed_engine::pieces::Pieces;
use seed_engine::program::members;
use zeroize::Zeroize;

/// The sets whose products are added before a reduction.
const SPAN: usize = if cfg!(any(test, feature = "lab")) { 2 } else { MOST };
const MOST: usize = 1 << 14;
// A bundle takes one product for each of up to 15 lanes.
const _: () = assert!(15 * (MOST as u64) < u64::MAX / (Q as u64 * Q as u64));
#[cfg(not(lean))]
const _: () = assert!(SPAN >= 1 && SPAN <= MOST);
/// Coefficients of u.
const N: usize = 256;

/// A modulus from 2^26 to 2^49, with division in constant time.
#[derive(Clone, Copy)]
pub struct Modulus {
    /// The modulus.
    pub m: u64,
    /// Its greatest multiple under 2^64. Strings from it on are refused.
    pub room: u64,
    shift: u32,
    over: u64,
}

impl Modulus {
    /// For a public m.
    pub fn new(m: u64) -> Modulus {
        let shift = (m as usize).ilog2();
        Modulus { m, room: u64::MAX / m * m, shift, over: ((1u128 << (63 + shift)) / m as u128) as u64 }
    }

    /// Quotient and remainder of x, for x under 2^78.
    #[inline(always)]
    pub fn divide(&self, x: u128) -> (u64, u64) {
        let guess = (((x >> self.shift) as u64 as u128).wrapping_mul(self.over as u128) >> 63) as u64;
        let (mut quotient, mut rest) = (guess, (x as u64).wrapping_sub(guess.wrapping_mul(self.m)));
        for _ in 0..2usize {
            let under = rest.wrapping_sub(self.m) >> 63;
            quotient = quotient.wrapping_add(1 ^ under);
            rest = rest.wrapping_sub(self.m & under.wrapping_sub(1));
        }
        (quotient, rest)
    }

    /// x mod m, for x under 2^120.
    pub fn reduce(&self, x: u128) -> u64 {
        let high = self.divide(x >> 56).1 as u128;
        let middle = self.divide(high << 28 | (x >> 28) & 0xfff_ffff).1 as u128;
        self.divide(middle << 28 | x & 0xfff_ffff).1
    }

    /// The integer next to m x / under, a half up, modulo m, for public values.
    pub fn scaled(&self, x: u64, under: u64) -> u64 {
        ((2 * self.m as u128 * x as u128 + under as u128) / (2 * under as u128) % self.m as u128) as u64
    }

    /// a + b mod m.
    #[inline(always)]
    pub fn add(&self, a: u64, b: u64) -> u64 {
        let less = a.wrapping_add(b).wrapping_sub(self.m);
        less.wrapping_add(self.m & (less >> 63).wrapping_neg())
    }
}

/// phi_U of this holder in the Galois ring at a slot, modulo 2^32.
pub struct OverRing {
    half: usize,
    low: Vec<gr::Element>,
    high: Vec<[[u32; 8]; 8]>,
}

/// The products over all sets among the holders from first to before end.
fn ring_products(keys: &Keys, slot: usize, first: usize, end: usize) -> Vec<gr::Element> {
    let (e, mut factors, mut out) = (keys.terms.small(), Vec::new(), vec![gr::ONE; 1 << (end - first)]);
    for u in first..end {
        factors.push(gr::phi(e, 1 << u, keys.me as u8 + 1, keys.terms.slot(slot)));
    }
    for set in 1..out.len() {
        out[set] = gr::mul(e, &out[set & (set - 1)], &factors[set.trailing_zeros() as usize]);
    }
    out
}

/// The low 32 bits of each entry.
fn narrow_columns(columns: &[gr::Element; 8]) -> [[u32; 8]; 8] {
    let mut out = [[0; 8]; 8];
    for i in 0..64 {
        out[i / 8][i % 8] = columns[i / 8][i % 8] as u32;
    }
    out
}

impl OverRing {
    /// For a slot.
    pub fn new(keys: &Keys, slot: usize) -> OverRing {
        let (e, n, half) = (keys.terms.small(), keys.terms.n, keys.terms.n / 2);
        let upper = ring_products(keys, slot, half, n);
        let mut high = Vec::with_capacity(upper.len());
        for set in 0..upper.len() {
            high.push(narrow_columns(&gr::columns(e, &upper[set])));
        }
        OverRing { half, low: ring_products(keys, slot, 0, half), high }
    }

    /// The weight of a set.
    #[inline(always)]
    pub fn of(&self, set: Set) -> [u32; 8] {
        let (low, high) =
            (&self.low[set as usize & ((1 << self.half) - 1)], &self.high[set as usize >> self.half]);
        let mut out = [0u32; 8];
        for d in 0..8 {
            for c in 0..8 {
                out[c] = out[c].wrapping_add(high[d][c].wrapping_mul(low[d] as u32));
            }
        }
        out
    }
}

/// The same modulo M_0, at the point 0.
struct OverM {
    half: usize,
    low: Vec<u64>,
    high: Vec<u64>,
    m: Modulus,
}

/// x a^e modulo m, for e under 2^32.
fn times_power(x: u64, a: u64, e: u64, m: u64) -> u64 {
    let (mut out, mut square) = (x, a);
    for i in 0..32usize {
        if (e >> i) & 1 == 1 {
            out = out * square % m;
        }
        square = square * square % m;
    }
    out
}

/// The products over all sets among the holders from first to before end. A unit to the power order is 1.
fn products(me: usize, (m, order): (u64, u64), first: usize, end: usize) -> Vec<u64> {
    let (mut factors, mut out) = (Vec::new(), vec![1; 1 << (end - first)]);
    for u in first..end {
        factors.push(times_power((u as u64 + m - me as u64) % m, u as u64 + 1, order - 1, m));
    }
    for set in 1..out.len() {
        let next = out[set & (set - 1)] * factors[set.trailing_zeros() as usize] % m;
        out[set] = next;
    }
    out
}

impl OverM {
    fn new(keys: &Keys, p: &Profile) -> OverM {
        let (n, half, primes, m, mut order) = (keys.terms.n, keys.terms.n / 2, p.primes(), p.modulus(), 1);
        for i in 0..5 {
            order *= primes[i] as u64 - 1;
        }
        let (low, high) = (products(keys.me, (m, order), 0, half), products(keys.me, (m, order), half, n));
        OverM { half, low, high, m: Modulus::new(m) }
    }

    #[inline(always)]
    fn of(&self, set: Set) -> u64 {
        let (low, high) = (set as usize & ((1 << self.half) - 1), set as usize >> self.half);
        self.m.divide((self.low[low] * self.high[high]) as u128).1
    }
}

/// The points of the sources of an attempt.
#[derive(Default)]
pub struct OfAttempt {
    /// mu at 0, by place.
    pub mask: Vec<u32>,
    /// mu over the lanes, by bundle.
    pub packed: Vec<u32>,
    /// The second form of r, modulo m_0.
    pub u: Vec<u64>,
    /// In two rounds gamma modulo P.
    pub gamma: Vec<u64>,
    /// Its scaled form.
    pub scaled: Vec<u64>,
    /// In two rounds K of each garbler.
    pub labels: Vec<u32>,
    /// The own value of K, at a garbler.
    pub own: Vec<u32>,
}

impl Drop for OfAttempt {
    fn drop(&mut self) {
        self.mask.zeroize();
        self.packed.zeroize();
        self.u.zeroize();
        self.gamma.zeroize();
        self.scaled.zeroize();
        self.labels.zeroize();
        self.own.zeroize();
    }
}

/// The points of all sources of a batch.
#[derive(Default)]
pub struct Drawn {
    /// By attempt.
    pub attempts: Vec<OfAttempt>,
    /// By slot the planes of r, modulo 2^32.
    pub r: Vec<Vec<u64>>,
    /// By kit the mask modulo m_0.
    pub masks: Vec<u64>,
    /// By slot the planes of the scaled forms of the masks, modulo 2^32.
    pub scaled: Vec<Vec<u64>>,
    /// In two rounds Delta of all holders.
    pub steps: Vec<u32>,
    /// The own value of Delta.
    pub own_step: Vec<u32>,
}

impl Drop for Drawn {
    fn drop(&mut self) {
        self.r.zeroize();
        self.masks.zeroize();
        self.scaled.zeroize();
        self.steps.zeroize();
        self.own_step.zeroize();
    }
}

/// The weights of one set.
struct Weights {
    ring: [u32; 8],
    /// At 0, and then in each lane times l_s(j).
    q: [u32; 16],
    p: u64,
    /// Modulo m_0.
    m: u64,
    /// The halves of the factors of the second form of r.
    halves: [u64; 4],
}

/// The tables of weights that all slots share.
struct Over {
    q: Vec<OverQ>,
    factors: Vec<u32>,
    p: OverP,
    m: Option<OverM>,
}

/// Sums of labels: the points by rank of the owner, and the own value.
struct Labels {
    points: Vec<u128>,
    own: Vec<u128>,
}

impl Drop for Labels {
    fn drop(&mut self) {
        self.points.zeroize();
        self.own.zeroize();
    }
}

/// The sums of one attempt.
struct Sums {
    first: usize,
    garblers: Vec<usize>,
    mask: Vec<u64>,
    packed: Vec<u64>,
    ring: Vec<u32>,
    low: Vec<u64>,
    high: Vec<u64>,
    gamma: Vec<u128>,
    scaled: Vec<u128>,
    labels: Labels,
}

impl Drop for Sums {
    fn drop(&mut self) {
        self.mask.zeroize();
        self.packed.zeroize();
        self.ring.zeroize();
        self.low.zeroize();
        self.high.zeroize();
        self.gamma.zeroize();
        self.scaled.zeroize();
    }
}

/// The sums of the kits of one slot.
struct Kits {
    firsts: Vec<usize>,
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
    sums: Vec<Sums>,
    kits: Kits,
    /// The holders whose Delta this slot reads.
    owners: usize,
    runs: Vec<(usize, usize)>,
    words: Vec<u64>,
    #[cfg(feature = "whitened")]
    number: usize,
}

impl Drop for Slot {
    fn drop(&mut self) {
        self.words.zeroize();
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

/// Adds each lane times its weight.
#[inline(always)]
fn add_lanes(sums: &mut [u64], x: &[u32], lanes: usize, weights: &[u32; 16]) {
    let mut from = 0;
    for s in 0..lanes {
        let len = in_slot(PLACES[0], lanes, s);
        add_scaled(sums, &x[from..from + len], weights[1 + s]);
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

/// Adds the pieces (m r + coin) / 2^n, where the coins follow the N values of r.
#[inline(always)]
fn add_tossed(low: &mut [u64], high: &mut [u64], x: &[u32], (n, m, fair): (usize, u64, bool), h: &[u64; 4]) {
    let (mask, m, coins) = (gr::mask(n), m as u32 as u64, &x[N..2 * N]);
    let (keep, half) = if fair { (mask, 0) } else { (0, 1 << (n - 1)) };
    for i in 0..N {
        let sum = (x[i] as u64 & mask).wrapping_mul(m).wrapping_add(coins[i] as u64 & keep | half);
        let t = (sum >> n) as u32 as u64;
        low[i] = low[i].wrapping_add(t.wrapping_mul(h[2]));
        high[i] = high[i].wrapping_add(t.wrapping_mul(h[3]));
    }
}

/// Adds strings of eight bytes times a weight.
#[inline(always)]
fn add_strings(sums: &mut [u128], x: &[u64], weight: u64) {
    for i in 0..x.len() {
        sums[i] = sums[i].wrapping_add((x[i] as u128).wrapping_mul(weight as u128));
    }
}

/// A value under a modulus from a string, and its scaled piece on the coin from a second string.
#[inline(always)]
fn scale(from: &Modulus, to: u64, x: u64, coin: u64, fair: bool) -> (u64, u64) {
    let (value, coin) = (from.divide(x as u128).1, from.divide(coin as u128).1);
    let coin = if fair { coin } else { from.m / 2 };
    (value, from.divide((value as u128).wrapping_mul(to as u128).wrapping_add(coin as u128)).0)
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

fn narrow(sums: &[u64]) -> Vec<u32> {
    let mut out = vec![0; sums.len()];
    for i in 0..sums.len() {
        out[i] = sums[i] as u32;
    }
    out
}

fn reduce_large(sums: &[u128]) -> Vec<u64> {
    let mut out = vec![0; sums.len()];
    for i in 0..sums.len() {
        out[i] = large::reduce_long(sums[i]);
    }
    out
}

fn reduce_all(m: &Modulus, sums: &[u128]) -> Vec<u64> {
    let mut out = vec![0; sums.len()];
    for i in 0..sums.len() {
        out[i] = m.reduce(sums[i]);
    }
    out
}

fn reduce_labels(m: &Modulus, sums: &[u128]) -> Vec<u32> {
    let mut out = vec![0; sums.len()];
    for i in 0..sums.len() {
        out[i] = m.reduce(sums[i]) as u32;
    }
    out
}

/// Whether the set lacks this holder.
#[inline(always)]
fn lacks(set: Set, holder: usize) -> bool {
    (set >> holder) & 1 == 0
}

/// The first block of the label of the garbler with this rank.
fn label(first: usize, rank: usize) -> usize {
    first + sources::LABELS + sources::LABEL_BLOCKS * rank
}

/// l_s at the point of holder j.
fn lane_factor(lanes: usize, s: usize, j: usize) -> u32 {
    let (mut above, mut below) = (1, 1);
    for t in 0..lanes {
        if t != s {
            above = ring::mul(above, (j + t + 2) as u32);
            below = ring::mul(below, ring::sub(t as u32, s as u32));
        }
    }
    ring::mul(above, fq::inverse(below))
}

impl Over {
    fn new(keys: &Keys, p: &Profile) -> Over {
        let (mut q, mut factors) = (Vec::new(), Vec::new());
        q.push(OverQ::new(keys, 0));
        factors.push(1);
        for s in 0..p.lanes() {
            q.push(OverQ::new(keys, s + 1));
            factors.push(lane_factor(p.lanes(), s, keys.me));
        }
        let m = if p.form == Form::Two { Some(OverM::new(keys, p)) } else { None };
        Over { q, factors, p: OverP::new(keys), m }
    }

    /// The first count weights modulo q.
    #[inline(always)]
    fn q(&self, set: Set, count: usize) -> [u32; 16] {
        let mut out = [0; 16];
        for s in 0..count {
            out[s] = ring::mul(self.q[s].of(set), self.factors[s]);
        }
        out
    }

    #[inline(always)]
    fn m(&self, set: Set, p: u64) -> u64 {
        if let Some(over) = &self.m { over.of(set) } else { p }
    }
}

impl Sums {
    fn new(p: &Profile, turn: usize, attempt: usize) -> Sums {
        let two = (p.form == Form::Two) as usize;
        Sums {
            first: sources::attempt(attempt),
            garblers: if two == 1 { members(p.garblers(turn, attempt)) } else { Vec::new() },
            mask: vec![0; PLACES[0]],
            packed: vec![0; p.bundles()],
            ring: vec![0; p.small().m * N],
            low: vec![0; N],
            high: vec![0; N],
            gamma: vec![0; two * GAMMA],
            scaled: vec![0; two * GAMMA],
            labels: Labels { points: vec![0; two * LABEL * (p.late() + 1)], own: vec![0; two * LABEL] },
        }
    }

    /// Appends the runs of blocks that the set gives.
    fn runs(&self, set: Set, blocks: usize, runs: &mut Vec<(usize, usize)>) {
        runs.push((self.first, blocks));
        for g in 0..self.garblers.len() {
            if lacks(set, self.garblers[g]) {
                runs.push((label(self.first, g), sources::LABEL_BLOCKS));
            }
        }
    }

    /// Whether this holder garbles.
    fn has(&self, me: usize) -> bool {
        let mut out = false;
        for g in 0..self.garblers.len() {
            out |= self.garblers[g] == me;
        }
        out
    }
}

impl Kits {
    fn new(p: &Profile, slot: usize, count: usize) -> Kits {
        let mut firsts = Vec::with_capacity(count);
        for i in 0..count {
            firsts.push(sources::kit(p.slots * i + slot));
        }
        Kits { firsts, masks: vec![0; count], scaled: vec![[0; 8]; count] }
    }

    /// The m planes of the scaled forms.
    fn planes(&self, m: usize) -> Vec<u64> {
        let count = self.scaled.len();
        let mut out = vec![0; m * count];
        for k in 0..out.len() {
            out[k] = self.scaled[k % count][k / count] as u64;
        }
        out
    }
}

impl Slot {
    fn new(keys: &Keys, p: &Profile, order: &Order, slot: usize, blocks: usize) -> Slot {
        let (attempts, kits) =
            (in_slot(order.attempts, p.slots, slot), in_slot(order.made_kits(p), p.slots, slot));
        let mut sums = Vec::with_capacity(attempts);
        for i in 0..attempts {
            sums.push(Sums::new(p, order.turn, p.slots * i + slot));
        }
        let owners = if p.form == Form::Two && slot == 0 { p.n } else { 0 };
        let words = vec![0; attempts * (2 * blocks + LABEL * (p.late() + 1)) + 2 * kits + LABEL * owners];
        let (over, kits) = (OverRing::new(keys, slot), Kits::new(p, slot, kits));
        Slot {
            over,
            sums,
            kits,
            owners,
            runs: Vec::new(),
            words,
            #[cfg(feature = "whitened")]
            number: slot,
        }
    }

    /// Lists the runs of blocks that the set gives.
    fn list(&mut self, set: Set, blocks: usize) {
        self.runs.clear();
        for i in 0..self.sums.len() {
            self.sums[i].runs(set, blocks, &mut self.runs);
        }
        for i in 0..self.kits.firsts.len() {
            self.runs.push((self.kits.firsts[i], 1));
        }
        for j in 0..self.owners {
            if lacks(set, j) {
                self.runs.push((sources::step(j), sources::LABEL_BLOCKS));
            }
        }
    }

    /// The m planes of r.
    fn planes(&self, m: usize) -> Vec<u64> {
        let count = self.sums.len();
        let mut out = vec![0; m * N * count];
        for k in 0..out.len() {
            out[k] = self.sums[k / N % count].ring[N * (k / N / count) + k % N] as u64;
        }
        out
    }
}

/// What all slots share.
struct Task {
    p: Profile,
    me: usize,
    pieces: Pieces,
    fair: bool,
    /// The bits of the low halves of factors.
    half: usize,
    /// The blocks of an attempt before its labels.
    blocks: usize,
    m: Modulus,
    large: Modulus,
    over: Over,
    x: Vec<[u32; 2]>,
    #[cfg(feature = "whitened")]
    tosses: Option<whitened::Tosses>,
}

impl Drop for Task {
    fn drop(&mut self) {
        self.x.zeroize();
    }
}

impl Task {
    fn new(keys: &Keys, p: &Profile, rid: &Digest, fair: bool) -> Task {
        let (half, blocks) = if p.form == Form::Two { (14, sources::LABELS) } else { (25, sources::R_COIN) };
        Task {
            p: *p,
            me: keys.me,
            pieces: Pieces::new(keys, &sources::name(rid)),
            fair,
            half,
            blocks,
            m: Modulus::new(p.modulus()),
            large: Modulus::new(large::P),
            over: Over::new(keys, p),
            x: vec![[0; 2]; PLACES[0] / 2],
            #[cfg(feature = "whitened")]
            tosses: whitened::Tosses::new(keys, rid),
        }
    }

    /// The weights of a set, with count of them modulo q. All but those of r, rho and gamma read the set for signers.
    #[inline(always)]
    fn weights(&self, ring: &OverRing, (set, signed): (Set, Set), count: usize) -> Weights {
        let (p, mask) = (self.over.p.of(set), gr::mask(self.half));
        let m = self.over.m(signed, if signed == set { p } else { self.over.p.of(signed) });
        let whole = large::mul(m, large::P >> self.p.ring(0));
        let halves = [whole & mask, whole >> self.half, m & mask, m >> self.half];
        Weights { ring: ring.of(set), q: self.over.q(signed, count), p, m, halves }
    }

    fn add_mu(&mut self, at: usize, words: &[u64], w: &Weights, sums: &mut Sums) {
        split(words, (1 << 23) - 1, &mut self.x);
        mend_q(&self.pieces, at, 4 * sums.first, &mut self.x);
        add_scaled(&mut sums.mask, self.x.as_flattened(), w.q[0]);
        add_lanes(&mut sums.packed, self.x.as_flattened(), self.p.lanes(), &w.q);
    }

    fn add_r(&mut self, words: &[u64], w: &Weights, sums: &mut Sums) {
        split(words, u32::MAX, &mut self.x);
        let (x, n) = (self.x.as_flattened(), self.p.ring(0));
        add_planes(&mut sums.ring, &x[..N], self.p.small().m, &w.ring);
        if self.p.form == Form::Three {
            add_rounded(&mut sums.low[..N], &mut sums.high[..N], &x[..N], n, &w.halves);
        } else {
            let by = (n, self.m.m, self.fair);
            add_tossed(&mut sums.low[..N], &mut sums.high[..N], &x[..2 * N], by, &w.halves);
        }
    }

    fn add_gamma(&self, at: usize, words: &mut [u64], w: &Weights, sums: &mut Sums) {
        sources::mend(&self.pieces, at, sums.first + sources::GAMMA, words, self.large.room);
        for i in 0..GAMMA {
            let (value, piece) = scale(&self.large, self.m.m, words[i], words[GAMMA + i], self.fair);
            sums.gamma[i] = sums.gamma[i].wrapping_add((value as u128).wrapping_mul(w.p as u128));
            sums.scaled[i] = sums.scaled[i].wrapping_add(piece.wrapping_mul(w.m) as u128);
        }
    }

    /// Adds the label of an owner at this rank.
    fn add_label(
        &self,
        at: usize,
        (block, owner, rank): (usize, usize, usize),
        x: &mut [u64],
        w: u64,
        sums: &mut Labels,
    ) {
        sources::mend(&self.pieces, at, block, x, self.m.room);
        add_strings(&mut sums.points[LABEL * rank..], x, w);
        if owner == self.me {
            add_strings(&mut sums.own, x, 1);
        }
    }

    /// Adds the labels of the garblers outside the set, from word from on, and gives the next word.
    fn add_labels(
        &self,
        (at, set): (usize, Set),
        words: &mut [u64],
        mut from: usize,
        w: u64,
        sums: &mut Sums,
    ) -> usize {
        for g in 0..sums.garblers.len() {
            if lacks(set, sums.garblers[g]) {
                let name = (label(sums.first, g), sums.garblers[g], g);
                self.add_label(at, name, &mut words[from..from + LABEL], w, &mut sums.labels);
                from += LABEL;
            }
        }
        from
    }

    /// The same for all pieces of an attempt.
    fn add_attempt(
        &mut self,
        (at, set): (usize, Set),
        words: &mut [u64],
        from: usize,
        w: &Weights,
        sums: &mut Sums,
    ) -> usize {
        let (r, end) = (from + 2 * sources::R, from + 2 * self.blocks);
        self.add_mu(at, &words[from..r], w, sums);
        if self.p.form == Form::Two {
            let gamma = from + 2 * sources::GAMMA;
            self.add_r(&words[r..gamma], w, sums);
            self.add_gamma(at, &mut words[gamma..end], w, sums);
        } else {
            self.add_r(&words[r..end], w, sums);
        }
        let next = self.add_labels((at, set), words, end, w.m, sums);
        if (at + 1).is_multiple_of(SPAN) {
            self.fold(sums);
        }
        next
    }

    fn add_kit(&self, at: usize, pair: &mut [u64], w: &Weights, kits: &mut Kits, i: usize) {
        sources::mend(&self.pieces, at, kits.firsts[i], pair, self.m.room);
        let (value, piece) = scale(&self.m, 1 << CIRCLE, pair[0], pair[1], self.fair);
        kits.masks[i] = kits.masks[i].wrapping_add((value as u128).wrapping_mul(w.m as u128));
        let mut sum = kits.scaled[i];
        for c in 0..8 {
            sum[c] = sum[c].wrapping_add(w.ring[c].wrapping_mul(piece as u32));
        }
        kits.scaled[i] = sum;
    }

    /// Adds the pieces of set number at.
    fn add_set(&mut self, (keys, at): (&Keys, usize), slot: &mut Slot, steps: &mut Labels) {
        let (set, count) =
            (self.pieces.sets()[at], if slot.sums.is_empty() { 0 } else { self.p.lanes() + 1 });
        let w = self.weights(&slot.over, (set, sources::form(keys, at, set)), count);
        slot.list(set, self.blocks);
        self.pieces.read(at, &slot.runs, &mut slot.words);
        #[cfg(feature = "whitened")]
        self.toss(at, slot);
        let mut from = 0;
        for i in 0..slot.sums.len() {
            from = self.add_attempt((at, set), &mut slot.words, from, &w, &mut slot.sums[i]);
        }
        for i in 0..slot.kits.firsts.len() {
            self.add_kit(at, &mut slot.words[from..from + 2], &w, &mut slot.kits, i);
            from += 2;
        }
        for j in 0..slot.owners {
            if lacks(set, j) {
                self.add_label(at, (sources::step(j), j, j), &mut slot.words[from..from + LABEL], w.m, steps);
                from += LABEL;
            }
        }
    }

    fn fold(&self, sums: &mut Sums) {
        fold_q(&mut sums.mask);
        fold_q(&mut sums.packed);
        fold_halves(&self.m, self.half, &mut sums.low, &mut sums.high);
    }

    fn finish(&self, sums: &mut Sums) -> OfAttempt {
        self.fold(sums);
        OfAttempt {
            mask: by_place(self.p.lanes(), &sums.mask),
            packed: narrow(&sums.packed),
            u: sums.low.to_vec(),
            gamma: reduce_large(&sums.gamma),
            scaled: reduce_all(&self.m, &sums.scaled),
            labels: reduce_labels(&self.m, &sums.labels.points),
            own: reduce_labels(&self.m, &sums.labels.own[..LABEL * sums.has(self.me) as usize]),
        }
    }

    /// Draws the items of slot number s.
    fn slot(&mut self, (keys, s): (&Keys, usize), slot: &mut Slot, steps: &mut Labels, out: &mut Drawn) {
        let (slots, m, empty) =
            (self.p.slots, self.p.small().m, slot.sums.len() + slot.kits.firsts.len() == 0);
        for at in 0..if empty { 0 } else { self.pieces.sets().len() } {
            self.add_set((keys, at), slot, steps);
        }
        out.r.push(slot.planes(m));
        out.scaled.push(slot.kits.planes(m));
        for i in 0..slot.sums.len() {
            out.attempts[slots * i + s] = self.finish(&mut slot.sums[i]);
        }
        for i in 0..slot.kits.masks.len() {
            out.masks[slots * i + s] = self.m.reduce(slot.kits.masks[i]);
        }
    }
}

/// Draws all these sources of a batch. The caller wipes the stack.
pub fn batch(keys: &Keys, p: &Profile, order: &Order, rid: &Digest, without: u64) -> Drawn {
    let mut task = Task::new(keys, p, rid, rule::holds(without, rule::FAIR_ROUNDING));
    let (mut out, two) = (Drawn::default(), (p.form == Form::Two) as usize);
    for _ in 0..order.attempts {
        out.attempts.push(OfAttempt::default());
    }
    out.masks = vec![0; order.made_kits(p)];
    let mut steps = Labels { points: vec![0; two * LABEL * p.n], own: vec![0; two * LABEL] };
    for s in 0..p.slots {
        let mut slot = Slot::new(keys, p, order, s, task.blocks);
        task.slot((keys, s), &mut slot, &mut steps, &mut out);
    }
    (out.steps, out.own_step) = (reduce_labels(&task.m, &steps.points), reduce_labels(&task.m, &steps.own));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_scaled_piece_is_fair_on_its_coin_only() {
        let p = Profile::row(Form::Two, 3, 4, 1).unwrap();
        let (m, large) = (Modulus::new(p.modulus()), Modulus::new(large::P));
        for (from, to) in [(m, 1 << CIRCLE), (large, 1 << CIRCLE), (large, m.m)] {
            let (value, count) = (from.m / 7, 100_000);
            let part = (value as u128 * to as u128 % from.m as u128) as f64 / from.m as f64;
            let mean = |fair| {
                let low = (value as u128 * to as u128 / from.m as u128) as u64;
                let up = |i: u64| scale(&from, to, value + from.m, from.m / count * i, fair).1 - low;
                (0..count).map(up).sum::<u64>() as f64 / count as f64
            };
            assert!((mean(true) - part).abs() < 1e-3 && (mean(false) - part).abs() > 0.1);
        }
    }

    /// The largest strings modulo q and P and pieces of r under the largest weights, on nine lanes, with a reduction after each
    /// full span of the library.
    #[test]
    fn long_spans_hold_the_largest_words() {
        use seed_engine::keys::{Long, Terms, deal};
        let terms = Terms { n: 17, f: 8, holders: [0; 64], long: Long::Aes, slots: 1 };
        let keys = deal(&terms, &[5; 64], &[1; 64]).unwrap().remove(0);
        for form in [Form::Three, Form::Two] {
            let p = Profile::row(form, 17, 17, 8).unwrap();
            let mut task = Task::new(&keys, &p, &[3; 64], true);
            let (m, top, count) = (task.m.m, gr::mask(task.half), 17 * MOST);
            let w = Weights { ring: [0; 8], q: [Q - 1; 16], p: large::P - 1, m: m - 1, halves: [top; 4] };
            let mut words = vec![u64::MAX; 2 * task.blocks];
            words[..2 * sources::R].fill((Q as u64 - 1) << 32 | (Q as u64 - 1));
            words[2 * sources::R + 64 * (1 + (form == Form::Two) as usize) * 2..].fill(large::P - 1);
            let mut sums = |times: usize| {
                let mut sums = Sums::new(&p, 0, 0);
                for i in 1..=times {
                    // The index is odd, so that a span of two ends, when a span of the library does.
                    task.add_attempt(((i % MOST == 0) as usize, p.all()), &mut words, 0, &w, &mut sums);
                }
                task.finish(&mut sums)
            };
            let (one, all) = (sums(1), sums(count));
            let times = |x: u64, by: u64| (x as u128 * count as u128 % by as u128) as u64;
            let short =
                |x: &[u32], y: &[u32]| x.iter().zip(y).all(|(x, y)| times(*x as u64, Q as u64) == *y as u64);
            let long = |x: &[u64], y: &[u64], by| x.iter().zip(y).all(|(x, y)| times(*x, by) == *y);
            assert!(
                short(&one.mask, &all.mask) && short(&one.packed, &all.packed) && long(&one.u, &all.u, m)
            );
            assert!(long(&one.gamma, &all.gamma, large::P) && long(&one.scaled, &all.scaled, m));
        }
    }

    #[test]
    fn division_follows_the_long_rule() {
        let mut x = 1u128;
        for m in [large::P, 95_041_567, 259_106_347].map(Modulus::new) {
            for i in 0..100_000u128 {
                x = x.wrapping_mul(0x2545_f491_4f6c_dd1d_9e37_79b9_7f4a_7c15).wrapping_add(i);
                let (short, long, by) = (x >> 50, x >> 8, m.m as u128);
                for y in [short, short / by * by, (short / by * by).max(1) - 1, (1 << 78) - 1 - i] {
                    assert_eq!(m.divide(y), ((y / by) as u64, (y % by) as u64));
                }
                assert_eq!(m.reduce(long) as u128, long % by);
            }
        }
    }
}
