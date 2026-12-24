//! The sources of a batch and the lock keys, in all their forms.
use crate::forms::Both;
use crate::order::Order;
use crate::profile::Profile;
use crate::rule;
use crate::streams;
use frazil::draw::Modulus;
use frazil::draw::OverRing;
use frazil::items::in_slot;
use frazil::profile::CIRCLE;
use frazil::sources::OverE;
use frazil::sources::mend;
use seed_engine::Set;
use seed_engine::gr;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::large;
use seed_engine::pieces::Pieces;
use seed_engine::small::Small;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The sets whose products are added before a reduction.
const SPAN: usize = if cfg!(any(test, feature = "lab")) { 2 } else { LONG };
const LONG: usize = 1 << 14;
const _: () = assert!(u128::MAX / (LONG as u128 + 1) > u64::MAX as u128 * large::P as u128);
#[cfg(not(lean))]
const _: () = assert!(SPAN >= 1 && SPAN <= LONG);
/// The first block of kits, and the room of each.
const KITS: (usize, usize) = (1 << 30, 128);

/// phi_U of this holder at a slot, modulo P and in E.
struct Over {
    half: usize,
    p: [Vec<u64>; 2],
    e: OverE,
}

/// Appends all entries times a factor.
fn double(out: &mut Vec<u64>, factor: u64) {
    for set in 0..out.len() {
        out.push(large::mul(out[set], factor));
    }
}

/// The weights modulo P of all sets among the helpers from first to before end.
fn part(keys: &Keys, slot: usize, first: usize, end: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(1 << (end - first));
    out.push(1);
    for u in first..end {
        double(&mut out, streams::phi(1 << u, keys.me, slot));
    }
    out
}

impl Over {
    fn new(keys: &Keys, slot: usize) -> Over {
        let (n, half) = (keys.terms.n, keys.terms.n / 2);
        Over { half, p: [part(keys, slot, 0, half), part(keys, slot, half, n)], e: OverE::new(keys, slot) }
    }

    #[inline(always)]
    fn large(&self, set: Set) -> u64 {
        large::mul(self.p[0][set as usize & ((1 << self.half) - 1)], self.p[1][set as usize >> self.half])
    }

    #[inline(always)]
    fn of(&self, set: Set) -> (u64, usize) {
        (self.large(set), self.e.of(set) as usize)
    }
}

/// The same for all slots.
fn overs(keys: &Keys, slots: usize) -> Vec<Over> {
    let mut out = Vec::with_capacity(slots);
    for s in 0..slots {
        out.push(Over::new(keys, s));
    }
    out
}

/// Sums of strings modulo P, and of elements of K by the halves of their weights.
struct Sums {
    p: Vec<u128>,
    k: Vec<u64>,
}

impl Drop for Sums {
    fn drop(&mut self) {
        self.p.zeroize();
        self.k.zeroize();
    }
}

/// Adds strings of eight bytes times a weight.
#[inline(always)]
fn add_strings(sums: &mut [u128], x: &[u64], weight: u64) {
    for i in 0..x.len() {
        sums[i] = sums[i].wrapping_add((x[i] as u128).wrapping_mul(weight as u128));
    }
}

/// Adds the words to row number row.
#[inline(always)]
fn add_row(sums: &mut [u64], row: usize, x: &[u64]) {
    let into = &mut sums[x.len() * row..][..x.len()];
    for i in 0..x.len() {
        into[i] ^= x[i];
    }
}

fn fold(totals: &mut [u128]) {
    for i in 0..totals.len() {
        totals[i] = large::reduce_long(totals[i]) as u128;
    }
}

fn reduce_large(sums: &[u128]) -> Vec<u64> {
    let mut out = vec![0; sums.len()];
    for i in 0..sums.len() {
        out[i] = large::reduce_long(sums[i]);
    }
    out
}

/// Adds a row of elements times a weight.
fn weigh_row(row: &[u64], weight: &K, out: &mut [K]) {
    for i in 0..out.len() {
        let x = &row[4 * i..];
        out[i] = out[i].plus(&K([x[0], x[1], x[2], x[3]]).times(weight));
    }
}

impl Sums {
    fn new(lens: [usize; 2]) -> Sums {
        Sums { p: vec![0; lens[0]], k: vec![0; 128 * lens[1]] }
    }

    #[inline(always)]
    fn add(&mut self, (p, k): (&[u64], &[u64]), weight: (u64, usize), folds: bool) {
        add_strings(&mut self.p, p, weight.0);
        add_row(&mut self.k, weight.1 & 15, k);
        add_row(&mut self.k, 16 + (weight.1 >> 4), k);
        if folds {
            fold(&mut self.p);
        }
    }

    fn finish(&self, e: Small) -> Both {
        let count = self.k.len() / 128;
        let mut out = Both { p: reduce_large(&self.p), k: vec![K::ZERO; count] };
        for a in 0..32usize {
            let weight = if a < 16 { a } else { (a - 16) << 4 };
            if weight >> e.m == 0 {
                weigh_row(&self.k[4 * count * a..], &K::embed(e, weight as u8), &mut out.k);
            }
        }
        out
    }
}

/// Adds the pieces of the lock keys in all slots.
fn add_locks(over: &[Over], set: Set, x: &[u64], folds: bool, sums: &mut [Sums]) {
    for s in 0..sums.len() {
        sums[s].add(x.split_at(4), over[s].of(set), folds);
    }
}

/// lambda and lambda' in each slot. The caller wipes the stack.
pub fn locks(keys: &Keys, kid: &Digest) -> Vec<Both> {
    let mut pieces = Pieces::new(keys, &hash::digest("frazil-outside/lock", &[kid]));
    let (over, mut sums, mut x) = (overs(keys, keys.terms.slots), Vec::new(), Zeroizing::new(vec![0u64; 8]));
    for _ in 0..keys.terms.slots {
        sums.push(Sums::new([4, 1]));
    }
    for at in 0..pieces.sets().len() {
        let set = pieces.sets()[at];
        pieces.read(at, &[(0, 4)], &mut x);
        mend(&pieces, at, 0, &mut x[..4], large::ROOM);
        add_locks(&over, set, &x, (at + 1).is_multiple_of(SPAN), &mut sums);
    }
    let mut out = Vec::with_capacity(sums.len());
    for s in 0..sums.len() {
        out.push(sums[s].finish(keys.terms.small()));
    }
    out
}

/// The points of the sources of a batch.
#[derive(Default)]
pub struct Drawn {
    /// By slot the planes of r, modulo 2^32.
    pub r: Vec<Vec<u64>>,
    /// By attempt the second form of r, with coefficient i in slot i modulo the slots.
    pub u: Vec<Vec<u64>>,
    /// By kit its wires.
    pub wires: Vec<Both>,
    /// By slot the planes of the scaled forms of the masks, modulo 2^32.
    pub scaled: Vec<Vec<u64>>,
}

impl Drop for Drawn {
    fn drop(&mut self) {
        self.r.zeroize();
        self.u.zeroize();
        self.scaled.zeroize();
    }
}

/// The sums of one slot, and the words of one set.
struct Slot {
    ring: OverRing,
    /// The attempts.
    here: usize,
    runs: Vec<(usize, usize)>,
    planes: Vec<u32>,
    long: Vec<u128>,
    sums: Vec<Sums>,
    scaled: Vec<u32>,
    words: Vec<u64>,
}

impl Drop for Slot {
    fn drop(&mut self) {
        self.planes.zeroize();
        self.long.zeroize();
        self.scaled.zeroize();
        self.words.zeroize();
    }
}

/// The words of a kit.
fn kit_words(p: &Profile) -> usize {
    p.wires()[0] + 1 + 4 * p.wires()[1]
}

impl Slot {
    fn new(keys: &Keys, p: &Profile, order: &Order, slot: usize) -> Slot {
        let (slots, m, each) = (p.slots(), p.inner.small().m, kit_words(p));
        let (here, kits) = (in_slot(order.counts[0], slots, slot), order.counts[1] / slots);
        let (mut runs, mut sums) = (Vec::new(), Vec::new());
        for i in 0..here {
            runs.push((64 * (slots * i + slot), 64));
        }
        for i in 0..kits {
            runs.push((KITS.0 + KITS.1 * (slots * i + slot), each / 2));
            sums.push(Sums::new(p.wires()));
        }
        let (planes, long) = (vec![0; here * m * 256], vec![0; here * 256]);
        let (scaled, words) = (vec![0; m * kits], vec![0; 128 * here + each * kits]);
        Slot { ring: OverRing::new(keys, slot), here, runs, planes, long, sums, scaled, words }
    }
}

/// The numbers of four bytes in 128 words.
#[inline(always)]
fn split(words: &[u64], x: &mut [u32; 256]) {
    for k in 0..128 {
        (x[2 * k], x[2 * k + 1]) = (words[k] as u32, (words[k] >> 32) as u32);
    }
}

#[inline(always)]
fn add_plane(plane: &mut [u32], x: &[u32], weight: u32) {
    for i in 0..plane.len() {
        plane[i] = plane[i].wrapping_add(x[i].wrapping_mul(weight));
    }
}

/// Adds the pieces P r / 2^n, rounded, each times its weight.
#[inline(always)]
fn add_rounded(to: &mut [u128], x: &[u32; 256], n: usize, weights: &[u64; 256]) {
    let mask = gr::mask(n);
    for k in 0..256 {
        let r = x[k] as u64 & mask;
        let up = r.wrapping_mul(large::P & mask).wrapping_add(1 << (n - 1)) >> n;
        let piece = r.wrapping_mul(large::P >> n).wrapping_add(up);
        to[k] = to[k].wrapping_add((piece as u128).wrapping_mul(weights[k] as u128));
    }
}

/// The piece of a mask, scaled on its coin.
#[inline(always)]
fn scale(big: &Modulus, x: u64, coin: u64) -> u32 {
    let (value, coin) = (big.divide(x as u128).1, big.divide(coin as u128).1);
    big.divide(((value as u128) << CIRCLE).wrapping_add(coin as u128)).0 as u32
}

/// What all slots share.
struct Task {
    pieces: Pieces,
    over: Vec<Over>,
    big: Modulus,
    e: Small,
    /// The bits of r.
    n: usize,
    /// The strings among the wires of a kit, and all its words.
    strings: usize,
    each: usize,
    /// By coefficient of u.
    weights: [u64; 256],
    x: [u32; 256],
}

impl Drop for Task {
    fn drop(&mut self) {
        self.x.zeroize();
    }
}

impl Task {
    fn new(keys: &Keys, p: &Profile, rid: &Digest) -> Task {
        Task {
            pieces: Pieces::new(keys, &hash::digest("frazil-outside/pieces", &[rid])),
            over: overs(keys, p.slots()),
            big: Modulus::new(large::P),
            e: p.inner.small(),
            n: p.inner.ring(0),
            strings: p.wires()[0],
            each: kit_words(p),
            weights: [0; 256],
            x: [0; 256],
        }
    }

    /// The weights of a set, which go round the slots.
    fn weigh(&mut self, set: Set) {
        let slots = self.over.len();
        for i in 0..256 {
            let weight = if i < slots { self.over[i].large(set) } else { self.weights[i - slots] };
            self.weights[i] = weight;
        }
    }

    /// Adds the pieces of attempt number i of the slot.
    #[inline(always)]
    fn add_attempt(&mut self, i: usize, w: &[u32; 8], slot: &mut Slot) {
        split(&slot.words[128 * i..][..128], &mut self.x);
        for c in 0..self.e.m {
            add_plane(&mut slot.planes[256 * (slot.here * c + i)..][..256], &self.x, w[c]);
        }
        add_rounded(&mut slot.long[256 * i..][..256], &self.x, self.n, &self.weights);
    }

    /// The same for kit number i.
    #[inline(always)]
    fn add_kit(&self, (at, i): (usize, usize), w: &[u32; 8], own: (u64, usize), slot: &mut Slot) {
        let (x, count) = (&mut slot.words[128 * slot.here + self.each * i..][..self.each], slot.sums.len());
        mend(&self.pieces, at, slot.runs[slot.here + i].0, &mut x[..self.strings + 1], large::ROOM);
        let piece = scale(&self.big, x[1], x[0]);
        for c in 0..self.e.m {
            slot.scaled[c * count + i] = slot.scaled[c * count + i].wrapping_add(piece.wrapping_mul(w[c]));
        }
        slot.sums[i].add(x[1..].split_at(self.strings), own, (at + 1).is_multiple_of(SPAN));
    }

    /// Adds the pieces of set number at to slot s.
    fn add_set(&mut self, at: usize, s: usize, slot: &mut Slot) {
        let set = self.pieces.sets()[at];
        let (w, own) = (slot.ring.of(set), self.over[s].of(set));
        self.pieces.read(at, &slot.runs, &mut slot.words);
        if slot.here > 0 {
            self.weigh(set);
        }
        for i in 0..slot.here {
            self.add_attempt(i, &w, slot);
        }
        for i in 0..slot.sums.len() {
            self.add_kit((at, i), &w, own, slot);
        }
    }

    /// Draws the items of slot s.
    fn slot(&mut self, s: usize, slot: &mut Slot, out: &mut Drawn) {
        let (slots, sets) =
            (self.over.len(), if slot.words.is_empty() { 0 } else { self.pieces.sets().len() });
        for at in 0..sets {
            self.add_set(at, s, slot);
        }
        for i in 0..slot.here {
            out.u[slots * i + s] = reduce_large(&slot.long[256 * i..][..256]);
        }
        for i in 0..slot.sums.len() {
            out.wires[slots * i + s] = slot.sums[i].finish(self.e);
        }
        out.r.push(widen(&slot.planes));
        out.scaled.push(widen(&slot.scaled));
    }
}

/// What tests change in the wires when they leave rules out.
fn loosen(p: &Profile, wires: &mut [Both], without: u64) {
    for y in 0..wires.len() {
        if !rule::holds(without, rule::KIT_FACTORS) && y >= p.slots() {
            let first = wires[y % p.slots()].p.clone();
            wires[y].p[5..].copy_from_slice(&first[5..]);
        }
        if !rule::holds(without, rule::SCREENS) {
            wires[y].p[1..5].fill(0);
            wires[y].k[0] = K::ZERO;
        }
        for i in 0..if rule::holds(without, rule::FACTORS) { 0 } else { p.keepers() } {
            wires[y].k[1 + 2 * i] = wires[y].k[2 + 2 * i];
        }
    }
}

/// Draws them. The caller wipes the stack.
pub fn batch(keys: &Keys, p: &Profile, order: &Order, rid: &Digest, without: u64) -> Drawn {
    let (mut task, mut out) = (Task::new(keys, p, rid), Drawn::default());
    (out.u, out.wires) = (vec![Vec::new(); order.counts[0]], vec![Both::default(); order.counts[1]]);
    for s in 0..p.slots() {
        let mut slot = Slot::new(keys, p, order, s);
        task.slot(s, &mut slot, &mut out);
    }
    loosen(p, &mut out.wires, without);
    out
}

fn widen(x: &[u32]) -> Vec<u64> {
    let mut out = vec![0; x.len()];
    for i in 0..x.len() {
        out[i] = x[i] as u64;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_long_span_holds_the_largest_words() {
        let mut sums = Sums::new([1, 0]);
        for i in 0..2 * LONG {
            sums.add((&[u64::MAX], &[]), (large::P - 1, 0), (i + 1) % LONG == 0);
        }
        let one = large::mul(u64::MAX % large::P, large::P - 1);
        assert_eq!(sums.p[0] as u64, large::mul(one, 2 * LONG as u64));
    }
}
