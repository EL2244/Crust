//! Positions in the stream of a batch, the weights of pieces, and whole values that parties expand when they need them.
use crate::rule;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::large;
use seed_engine::large::Six;
use seed_engine::pieces::Pieces;
use seed_engine::small::Small;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Blocks of an item.
const ROOM: usize = 4352;
/// The sets whose products under 2^113 are added before a reduction.
pub(crate) const SPAN: usize = if cfg!(any(test, feature = "lab")) { 2 } else { MOST };
const MOST: usize = 1 << 14;
const _: () = assert!((MOST as u128) < u128::MAX / (u64::MAX as u128 * large::P as u128));
#[cfg(not(lean))]
const _: () = assert!(SPAN >= 1 && SPAN <= MOST);

/// The name of the stream of a batch.
pub fn name(rid: &Digest) -> Digest {
    hash::digest("frazil/pieces", &[rid])
}

/// The first block of an attempt. Its parts follow at the offsets below.
pub fn attempt(index: usize) -> usize {
    ROOM * index
}

/// 256 numbers of four bytes for r, after 1,280 strings of four bytes for mu, lane by lane.
pub const R: usize = 320;
/// 256 numbers of four bytes for the coins that round r.
pub const R_COIN: usize = 384;
/// 128 strings of eight bytes for gamma, and 128 for the coins that round it.
pub const GAMMA: usize = 448;
/// 52 strings of eight bytes for K of each garbler, by rank.
pub const LABELS: usize = 576;
/// Blocks of a label.
pub const LABEL_BLOCKS: usize = 26;

/// The first block of a kit, which holds the strings of its mask and of the coin that rounds it.
pub fn kit(index: usize) -> usize {
    ROOM * ((1 << 20) + index)
}

/// sigma_i of a kit, which delta_i follows.
pub fn seed(index: usize, i: usize) -> usize {
    kit(index) + 1 + 4 * i
}

/// xi'_i of a kit.
pub fn keeper_key(index: usize, i: usize) -> usize {
    kit(index) + 128 + 3 * i
}

/// lambda'_i of a kit.
pub fn keeper_blind(index: usize, i: usize) -> usize {
    kit(index) + 224 + 3 * i
}

/// With fixed signers, the masks of the verdict bits of a kit.
pub fn verdicts(index: usize) -> usize {
    kit(index) + 320
}

/// The set that weighs the piece of seed number at for a signer.
#[inline(always)]
pub fn form(keys: &Keys, at: usize, set: Set) -> Set {
    if keys.signed().is_empty() { set } else { keys.signed()[at] }
}

/// The two elements of a coin.
pub fn coin(index: usize) -> usize {
    ROOM * ((2 << 20) + index)
}

/// xi_i of a coin, which the two elements of lambda_i follow.
pub fn coin_key(index: usize, i: usize) -> usize {
    coin(index) + 4 + 6 * i
}

/// Delta of holder i.
pub fn step(i: usize) -> usize {
    ROOM * (3 << 20) + LABEL_BLOCKS * i
}

/// phi_U of this holder in E at a slot, as a product of the parts for the low and the high numbers.
pub struct OverE {
    half: usize,
    parts: [Vec<u8>; 2],
    product: Vec<[u8; 256]>,
}

/// The products with a in E.
fn multiples(e: Small, a: u8) -> [u8; 256] {
    let mut out = [0; 256];
    for b in 0..1 << e.m {
        out[b] = e.mul(a, b as u8);
    }
    out
}

/// Appends all entries times a factor, whose products are given.
fn double_e(out: &mut Vec<u8>, by: &[u8; 256]) {
    for set in 0..out.len() {
        out.push(by[out[set] as usize]);
    }
}

/// The weights of all sets among the holders from first to before end.
fn part_e(keys: &Keys, slot: usize, product: &[[u8; 256]], first: usize, end: usize) -> Vec<u8> {
    let (e, mut out) = (keys.terms.small(), Vec::with_capacity(1 << (end - first)));
    out.push(1);
    for u in first..end {
        double_e(&mut out, &product[e.phi_at(1 << u, keys.me, keys.terms.slot(slot)) as usize]);
    }
    out
}

impl OverE {
    /// For a slot.
    pub fn new(keys: &Keys, slot: usize) -> OverE {
        let (e, n, half) = (keys.terms.small(), keys.terms.n, keys.terms.n / 2);
        let mut product = Vec::with_capacity(1 << e.m);
        for a in 0..1usize << e.m {
            product.push(multiples(e, a as u8));
        }
        let parts = [part_e(keys, slot, &product, 0, half), part_e(keys, slot, &product, half, n)];
        OverE { half, parts, product }
    }

    /// The weight of a set.
    #[inline(always)]
    pub fn of(&self, set: Set) -> u8 {
        let (low, high) = (set as usize & ((1 << self.half) - 1), set as usize >> self.half);
        self.product[self.parts[0][low] as usize][self.parts[1][high] as usize]
    }
}

/// The same modulo q, at the point -s.
pub struct OverQ {
    half: usize,
    parts: [Vec<u32>; 2],
}

fn double_q(out: &mut Vec<u32>, factor: u32) {
    for set in 0..out.len() {
        out.push(ring::mul(out[set], factor));
    }
}

fn part_q(keys: &Keys, s: usize, first: usize, end: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(1 << (end - first));
    out.push(1);
    for u in first..end {
        double_q(&mut out, fq::phi_at(1 << u, keys.me, s));
    }
    out
}

impl OverQ {
    /// For the point -s.
    pub fn new(keys: &Keys, s: usize) -> OverQ {
        let (n, half) = (keys.terms.n, keys.terms.n / 2);
        OverQ { half, parts: [part_q(keys, s, 0, half), part_q(keys, s, half, n)] }
    }

    /// The weight of a set.
    #[inline(always)]
    pub fn of(&self, set: Set) -> u32 {
        ring::mul(
            self.parts[0][set as usize & ((1 << self.half) - 1)],
            self.parts[1][set as usize >> self.half],
        )
    }
}

/// The same modulo P, at the point 0.
pub struct OverP {
    half: usize,
    parts: [Vec<u64>; 2],
}

fn double_p(out: &mut Vec<u64>, factor: u64) {
    for set in 0..out.len() {
        out.push(large::mul(out[set], factor));
    }
}

fn part_p(keys: &Keys, first: usize, end: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(1 << (end - first));
    out.push(1);
    for u in first..end {
        double_p(&mut out, large::phi(1 << u, keys.me));
    }
    out
}

impl OverP {
    /// For a holder.
    pub fn new(keys: &Keys) -> OverP {
        let (n, half) = (keys.terms.n, keys.terms.n / 2);
        OverP { half, parts: [part_p(keys, 0, half), part_p(keys, half, n)] }
    }

    /// The weight of a set.
    #[inline(always)]
    pub fn of(&self, set: Set) -> u64 {
        large::mul(
            self.parts[0][set as usize & ((1 << self.half) - 1)],
            self.parts[1][set as usize >> self.half],
        )
    }
}

/// Whether a string lies from room on, for room above 2^63. Only the verdict shows.
#[inline(always)]
fn refused(x: &[u64], room: u64) -> bool {
    let mut over = 0;
    for i in 0..x.len() {
        over |= x[i] & !x[i].wrapping_sub(room);
    }
    ct::open(over >> 63) == 1
}

/// Puts spares in the place of the strings of eight bytes from room on, for room above 2^63. The first one starts at this
/// block.
pub fn mend(pieces: &Pieces, at: usize, block: usize, x: &mut [u64], room: u64) {
    for i in 0..if refused(x, room) { x.len() } else { 0 } {
        if ct::open(x[i] >= room) {
            x[i] = pieces.spare_under(at, 4 * block + 2 * i, room);
        }
    }
}

/// A whole value: an element of K in two blocks, or of the field of P^6 elements in three.
#[derive(Clone, Copy)]
pub struct Want {
    /// Its first block.
    pub block: usize,
    /// Its slot, which is 0 modulo P.
    pub slot: usize,
    /// The set of its owner, whose sets give no piece, or the empty set.
    pub owner: Set,
}

/// Points of whole values, and the sums of all pieces, which are the values that this holder owns.
pub struct Expanded {
    /// Over K.
    pub k: Vec<K>,
    /// The sums over K.
    pub own_k: Vec<K>,
    /// Modulo P.
    pub p: Vec<Six>,
    /// The sums modulo P.
    pub own_p: Vec<Six>,
}

impl Drop for Expanded {
    fn drop(&mut self) {
        self.k.zeroize();
        self.own_k.zeroize();
        self.p.zeroize();
        self.own_p.zeroize();
    }
}

/// Expands these values from the stream of a batch, in one pass over the seeds. The caller wipes the stack.
pub fn expand(keys: &Keys, rid: &Digest, k: &[Want], p: &[Want]) -> Expanded {
    expand_under(keys, rid, k, p, 0)
}

/// Whether the set gives a piece. Tests may leave one set for each owner, the f holders after it.
#[inline(always)]
fn gives(keys: &Keys, want: &Want, set: Set, without: u64) -> bool {
    if rule::holds(without, rule::ALL_SETS) || want.owner == 0 {
        return want.owner & set == 0;
    }
    let after = ((1u64 << keys.terms.f) - 1) * 2 * want.owner as u64;
    (after | after >> keys.terms.n) as Set & ((1 << keys.terms.n) - 1) == set
}

/// The same over K, as a cheater runs it.
#[cfg(feature = "lab")]
pub fn expand_without(keys: &Keys, rid: &Digest, k: &[Want], without: u64) -> Expanded {
    expand_under(keys, rid, k, &[], without)
}

/// Appends a run, or lengthens the last one if the run follows it. On Keccak each run starts its pages anew.
fn join(out: &mut Vec<(usize, usize)>, first: usize, count: usize) {
    let len = out.len();
    if len > 0 && out[len - 1].0 + out[len - 1].1 == first {
        out[len - 1].1 += count;
    } else {
        out.push((first, count));
    }
}

/// The blocks of all values.
fn runs(k: &[Want], p: &[Want]) -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity(k.len() + p.len());
    for i in 0..k.len() {
        join(&mut out, k[i].block, 2);
    }
    for i in 0..p.len() {
        join(&mut out, p[i].block, 3);
    }
    out
}

/// Whether value i has the owner and the slot of the one before.
fn follows(k: &[Want], i: usize) -> bool {
    i > 0 && k[i - 1].owner == k[i].owner && k[i - 1].slot == k[i].slot
}

/// The first value of each run of values over K with one owner and slot, and then the number of values.
fn groups(k: &[Want]) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..k.len() {
        if !follows(k, i) {
            out.push(i);
        }
    }
    out.push(k.len());
    out
}

#[inline(always)]
fn xor_into(sums: &mut [u64], at: usize, part: &[[u8; 8]]) {
    let into = &mut sums[at..at + part.len()];
    for w in 0..into.len() {
        into[w] ^= u64::from_le_bytes(part[w]);
    }
}

/// The sums over K. A piece goes to the row for the low four bits of its weight, and to that for the high four.
struct Rows {
    groups: Vec<usize>,
    small: Vec<OverE>,
    weights: Vec<u8>,
    halves: usize,
    row: usize,
    sums: Zeroizing<Vec<u64>>,
}

impl Rows {
    fn new(keys: &Keys, k: &[Want]) -> Rows {
        let (row, halves, mut small) = (4 * k.len(), keys.terms.small().m.div_ceil(4), Vec::new());
        for s in 0..keys.terms.slots {
            small.push(OverE::new(keys, s));
        }
        let (weights, sums) = (vec![0; small.len()], Zeroizing::new(vec![0; 16 * halves * row]));
        Rows { groups: groups(k), small, weights, halves, row, sums }
    }

    /// The weights of a set in all slots.
    fn weigh(&mut self, set: Set) {
        for s in 0..self.small.len() {
            self.weights[s] = self.small[s].of(set);
        }
    }

    /// Adds the words from place from on under a weight.
    #[inline(always)]
    fn put(&mut self, weight: usize, from: usize, part: &[[u8; 8]]) {
        xor_into(&mut self.sums, self.row * (weight & 15) + from, part);
        if self.halves > 1 {
            xor_into(&mut self.sums, self.row * (16 + (weight >> 4)) + from, part);
        }
    }

    /// Adds the pieces of a set.
    fn add(&mut self, keys: &Keys, k: &[Want], (set, signed): (Set, Set), all: &[[u8; 8]], without: u64) {
        self.weigh(signed);
        for g in 0..self.groups.len() - 1 {
            let (from, to) = (self.groups[g], self.groups[g + 1]);
            if gives(keys, &k[from], set, without) {
                self.put(self.weights[k[from].slot] as usize, 4 * from, &all[4 * from..4 * to]);
            }
        }
    }

    /// The sums of value i for each bit of the weights, and then the sum of all pieces.
    fn planes(&self, i: usize) -> [K; 9] {
        let mut out = [K::ZERO; 9];
        for a in 0..16 * self.halves {
            let part = &self.sums[self.row * a + 4 * i..][..4];
            let bits = if a < 16 { a | 256 } else { (a - 16) << 4 };
            spread(&mut out, &K([part[0], part[1], part[2], part[3]]), bits);
        }
        out
    }
}

/// Adds x to the planes that the bits name.
fn spread(planes: &mut [K; 9], x: &K, bits: usize) {
    for c in 0..9 {
        if (bits >> c) & 1 == 1 {
            planes[c] = planes[c].plus(x);
        }
    }
}

/// The strings of the values modulo P, with their spares.
fn strings(pieces: &Pieces, at: usize, p: &[Want], part: &[[u8; 8]], words: &mut [u64]) {
    for i in 0..words.len() {
        words[i] = u64::from_le_bytes(part[i]);
    }
    for i in 0..if refused(words, large::ROOM) { p.len() } else { 0 } {
        mend(pieces, at, p[i].block, &mut words[6 * i..6 * i + 6], large::ROOM);
    }
}

/// Adds six strings times a weight, and then as they are.
#[inline(always)]
fn add_six(into: &mut [u128], part: &[u64], weight: u128) {
    for c in 0..6 {
        into[c] = into[c].wrapping_add((part[c] as u128).wrapping_mul(weight));
        into[6 + c] = into[6 + c].wrapping_add(part[c] as u128);
    }
}

fn add_p(
    keys: &Keys,
    p: &[Want],
    (set, weight): (Set, u64),
    words: &[u64],
    totals: &mut [u128],
    without: u64,
) {
    for i in 0..p.len() {
        if gives(keys, &p[i], set, without) {
            add_six(&mut totals[12 * i..12 * i + 12], &words[6 * i..6 * i + 6], weight as u128);
        }
    }
}

fn fold(totals: &mut [u128]) {
    for i in 0..totals.len() {
        totals[i] = large::reduce_long(totals[i]) as u128;
    }
}

fn six(totals: &[u128]) -> Six {
    let mut out = [0; 6];
    for c in 0..6 {
        out[c] = large::reduce_long(totals[c]);
    }
    Six(out)
}

/// One pass over the seeds.
fn gather(
    keys: &Keys,
    rid: &Digest,
    (k, p): (&[Want], &[Want]),
    rows: &mut Rows,
    totals: &mut [u128],
    without: u64,
) {
    let (mut pieces, over_p) = (Pieces::new(keys, &name(rid)), OverP::new(keys));
    let mut words = Zeroizing::new(vec![0u64; 6 * p.len()]);
    pieces.fix(&runs(k, p));
    for at in 0..pieces.sets().len() {
        let set = pieces.sets()[at];
        let signed = if rule::holds(without, rule::SIGNED_FORM) { form(keys, at, set) } else { set };
        pieces.fill(at);
        let all = pieces.filled().as_chunks::<8>().0;
        rows.add(keys, k, (set, signed), all, without);
        strings(&pieces, at, p, &all[4 * k.len()..], &mut words);
        add_p(keys, p, (set, over_p.of(signed)), &words, totals, without);
        if (at + 1).is_multiple_of(SPAN) {
            fold(totals);
        }
    }
}

/// The same, with rules left out.
pub(crate) fn expand_under(keys: &Keys, rid: &Digest, k: &[Want], p: &[Want], without: u64) -> Expanded {
    let (mut rows, mut totals) = (Rows::new(keys, k), Zeroizing::new(vec![0u128; 12 * p.len()]));
    gather(keys, rid, (k, p), &mut rows, &mut totals, without);
    let (e, zero) = (keys.terms.small(), Six::default());
    let (z, points, sums) = (K::powers(e), vec![K::ZERO; k.len()], vec![K::ZERO; k.len()]);
    let mut out = Expanded { k: points, own_k: sums, p: vec![zero; p.len()], own_p: vec![zero; p.len()] };
    for i in 0..k.len() {
        let planes = rows.planes(i);
        out.k[i] = K::dot(&z[..e.m], &planes[..e.m]);
        out.own_k[i] = planes[8];
    }
    for i in 0..p.len() {
        out.p[i] = six(&totals[12 * i..]);
        out.own_p[i] = six(&totals[12 * i + 6..]);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use seed_engine::keys::{Long, Terms, deal};

    #[test]
    fn points_interpolate_to_the_values_of_their_owners() {
        let terms = Terms { n: 7, f: 2, holders: [0; 64], long: Long::Aes, slots: 3 };
        let (keys, e) = (deal(&terms, &[5; 64], &[1; 64]).unwrap(), terms.small());
        let k = [Want { block: seed(3, 1), slot: 2, owner: 2 }, Want { block: coin(0), slot: 0, owner: 0 }];
        let p = [Want { block: keeper_key(3, 4), slot: 0, owner: 16 }];
        let all: Vec<_> = keys.iter().map(|x| expand(x, &[3; 64], &k, &p)).collect();
        let at = |panel: Set, i: usize| {
            let weight = |j| K::embed(e, e.lagrange_at(panel, j, terms.slot(k[i].slot)));
            (0..7)
                .filter(|j| panel >> j & 1 == 1)
                .fold(K::ZERO, |s, j| s.plus(&weight(j).times(&all[j].k[i])))
        };
        assert!(at(0b111, 0) == all[1].own_k[0] && at(0b1101000, 0) == all[1].own_k[0]);
        assert!(at(0b111, 1) == at(0b1101000, 1) && at(0b111, 1) != at(0b11, 1));
        let sum = (0..3).fold(Six::default(), |s, j| s.plus(&all[j].p[0].scale(large::lagrange(7, j))));
        assert_eq!(sum.0, all[4].own_p[0].0);
    }

    #[test]
    fn runs_that_follow_each_other_are_joined_and_give_the_same_values() {
        let want = |block| Want { block, slot: 0, owner: 0 };
        let (k, p) = ([4, 6, 10, 2, 12].map(want), [14, 17, 30, 20].map(want));
        assert_eq!(runs(&k, &p), [(4, 4), (10, 2), (2, 2), (12, 8), (30, 3), (20, 3)]);
        for long in [Long::Keccak, Long::Aes] {
            let terms = Terms { n: 4, f: 1, holders: [0; 64], long, slots: 1 };
            let keys = &deal(&terms, &[5; 64], &[1; 64]).unwrap()[0];
            let all = expand(keys, &[3; 64], &k, &p);
            assert!((0..5).all(|i| all.k[i] == expand(keys, &[3; 64], &k[i..=i], &[]).k[0]));
            assert!((0..4).all(|i| all.p[i].0 == expand(keys, &[3; 64], &[], &p[i..=i]).p[0].0));
        }
    }
}
