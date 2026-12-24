//! Short regions of words and strings, which read each stream once for all of them.
use super::keep_residues;
use super::keep_words;
use super::knows;
use super::numbers;
use super::numbers::Primes;
use super::of_primes;
use super::parts;
use super::spread;
use crate::Set;
use crate::ext::Sink;
use crate::fq;
use crate::keys::Keys;
use crate::keys::Long;
use crate::lanes;
use crate::long;
use crate::long::Kappa;
use crate::long::Reader;
use crate::program::Plan;
use crate::program::Region;
use crate::program::Unit;
use crate::store::Store;
use mldsa::Q;
use mldsa::ring;
use zeroize::Zeroizing;

/// The most blocks of a stream that count as short, and the most words of sums by weight.
const BLOCKS: usize = 256;
const WORDS: usize = 1 << 18;
/// The sets whose products are added before a reduction.
const SPAN: usize = if cfg!(test) { 5 } else { 1 << 14 };
const _: () = assert!((SPAN as u64) < u64::MAX / (Q as u64 * Q as u64) && SPAN as u128 <= numbers::FIT);

/// Regions, their first block and their end.
type Span = (Vec<usize>, usize, usize);

/// The regions of words and strings among these with their first block and their end, if they are short and many
/// and all residues lie in slot 0.
pub fn regions(plan: &Plan, these: &[bool]) -> Option<Span> {
    let (mut out, mut from, mut to, mut words, mut first) = (Vec::new(), usize::MAX, 0, 0, true);
    for r in 0..plan.regions.len() {
        let region = &plan.regions[r];
        if these[r] && region.len > 0 && matches!(region.unit, Unit::Word | Unit::String | Unit::Prime) {
            out.push(r);
            from = from.min(region.start);
            to = to.max(region.start + region.unit.blocks(region.len));
            words += (region.unit == Unit::Word) as usize * region.len;
            first &= (region.unit != Unit::String) | (region.slot == 0);
        }
    }
    let short = first && out.len() > 1 && to - from <= BLOCKS && words << plan.terms.small().m <= WORDS;
    if short { Some((out, from, to)) } else { None }
}

/// The sums of a region: words by the weight of their sets, or weighted and then plain sums.
struct Sums {
    narrow: Zeroizing<Vec<u64>>,
    wide: Zeroizing<Vec<u128>>,
    own: bool,
}

/// The words of a run of blocks.
struct Held(Zeroizing<Vec<u64>>);

impl Sink for Held {
    #[inline(always)]
    fn take(&mut self, at: usize, bytes: &[u8]) {
        let to = &mut self.0[2 * at..][..bytes.len() / 8];
        for i in 0..to.len() {
            to[i] = lanes::word(bytes, i);
        }
    }
}

/// Splits words into their two strings, and tells whether one is refused.
fn split(x: &mut [u32], words: &[u64]) -> bool {
    let (x, mut over) = (&mut x[..2 * words.len()], 0);
    for i in 0..words.len() {
        let (low, high) = (words[i] as u32 & 0x7f_ffff, (words[i] >> 32) as u32 & 0x7f_ffff);
        (x[2 * i], x[2 * i + 1]) = (low, high);
        over |= (Q - 1).wrapping_sub(low) | (Q - 1).wrapping_sub(high);
    }
    ct::open(over >> 31) == 1
}

/// Puts spare strings in place of refused ones. The first string has the number at.
fn mend(x: &mut [u32], long: Long, key: &Kappa, at: usize) {
    for i in 0..x.len() {
        if ct::open(x[i] >= Q) {
            x[i] = long::spare(long, key, at + i, false);
        }
    }
}

fn add_weighed(sums: &mut [u64], x: &[u32], weight: u32) {
    for i in 0..x.len() {
        sums[i] = sums[i].wrapping_add((x[i] as u64).wrapping_mul(weight as u64));
    }
}

/// Adds strings of four bytes, the first of which has the number at.
fn add_strings(
    sums: &mut Sums,
    words: &[u64],
    x: &mut [u32],
    weight: u32,
    long: Long,
    key: &Kappa,
    at: usize,
) {
    let len = sums.narrow.len() / 2;
    if split(x, words) {
        mend(&mut x[..len], long, key, at);
    }
    add_weighed(&mut sums.narrow[..len], &x[..len], weight);
    add_weighed(&mut sums.narrow[len..], &x[..sums.own as usize * len], 1);
}

fn add_words(into: &mut [u64], words: &[u64]) {
    for w in 0..words.len() {
        into[w] ^= words[w];
    }
}

/// The products in E over all subsets of the factors.
fn table_e(product: &[[u8; 256]], factors: &[u8]) -> Vec<u8> {
    let mut out = vec![1; 1 << factors.len()];
    for set in 1..out.len() {
        out[set] = product[out[set & (set - 1)] as usize][factors[set.trailing_zeros() as usize] as usize];
    }
    out
}

/// The same modulo q.
pub(super) fn table_q(factors: &[u32]) -> Vec<u32> {
    let mut out = vec![1; 1 << factors.len()];
    for set in 1..out.len() {
        out[set] = ring::mul(out[set & (set - 1)], factors[set.trailing_zeros() as usize]);
    }
    out
}

/// phi_U of this holder, as the product of the parts for the low and the high numbers.
struct Weights {
    half: usize,
    product: Vec<[u8; 256]>,
    /// In E, slot by slot.
    low: Vec<Vec<u8>>,
    high: Vec<Vec<u8>>,
    /// Modulo q, in slot 0.
    first: Vec<u32>,
    second: Vec<u32>,
}

impl Weights {
    fn new(keys: &Keys) -> Weights {
        let (e, n, half) = (keys.terms.small(), keys.terms.n, keys.terms.n / 2);
        let (mut factors, mut product) = (Vec::new(), vec![[0u8; 256]; 1 << e.m]);
        let (mut low, mut high) = (Vec::new(), Vec::new());
        for a in 0..1 << e.m {
            for b in 0..1 << e.m {
                product[a][b] = e.mul(a as u8, b as u8);
            }
        }
        for s in 0..keys.terms.slots {
            let mut ratios = Vec::new();
            for u in 0..n {
                ratios.push(e.phi_at(1 << u, keys.me, keys.terms.slot(s)));
            }
            low.push(table_e(&product, &ratios[..half]));
            high.push(table_e(&product, &ratios[half..]));
        }
        for u in 0..n {
            factors.push(fq::phi_at(1 << u, keys.me, 0));
        }
        Weights {
            half,
            product,
            low,
            high,
            first: table_q(&factors[..half]),
            second: table_q(&factors[half..]),
        }
    }

    fn small(&self, set: Set, slot: usize) -> usize {
        let (low, high) = (set as usize & ((1 << self.half) - 1), set as usize >> self.half);
        self.product[self.low[slot][low] as usize][self.high[slot][high] as usize] as usize
    }

    fn residue(&self, set: Set) -> u32 {
        let (low, high) = (set as usize & ((1 << self.half) - 1), set as usize >> self.half);
        ring::mul(self.first[low], self.second[high])
    }
}

fn room(keys: &Keys, region: &Region) -> Sums {
    let sizes = match region.unit {
        Unit::Word => (region.len << keys.terms.small().m, 0),
        Unit::String => (2 * region.len, 0),
        _ => (0, 2 * region.len),
    };
    let (narrow, wide) = (Zeroizing::new(vec![0; sizes.0]), Zeroizing::new(vec![0; sizes.1]));
    Sums { narrow, wide, own: knows(keys, region) }
}

/// Reduces the weighted sums of a region.
fn lower(region: &Region, sum: &mut Sums) {
    if region.unit == Unit::String {
        for w in 0..region.len {
            sum.narrow[w] = super::reduce(sum.narrow[w]) as u64;
        }
    } else if region.unit == Unit::Prime {
        for w in 0..region.len {
            sum.wide[w] = numbers::reduce(sum.wide[w]) as u128;
        }
    }
}

/// Adds the sums of each weight to the planes in which the weight has a bit, and to the plane of values.
fn join(run: &mut [u64], narrow: &[u64], m: usize, len: usize) {
    for a in 0..narrow.len() / len {
        for c in 0..m + 1 {
            if ((a | 1 << m) >> c) & 1 == 1 {
                add_words(&mut run[c * len..(c + 1) * len], &narrow[a * len..(a + 1) * len]);
            }
        }
    }
}

/// Sets the wires of a region from its sums.
fn finish(plan: &Plan, region: &Region, drawn: &[usize], sum: &Sums, store: &mut Store) {
    let (len, m) = (region.len, plan.terms.small().m);
    if region.unit == Unit::String {
        let (mut run, mut wires) = (Zeroizing::new(vec![0; 2 * len]), parts(plan, drawn, false, 1, sum.own));
        for w in 0..2 * len {
            run[w] = super::reduce(sum.narrow[w]);
        }
        spread(&mut wires, 0, &run, (1, len), 0, len);
        keep_residues(plan, wires, sum.own, store);
    } else if region.unit == Unit::Word {
        let mut run = Zeroizing::new(vec![0; (m + 1) * len]);
        join(&mut run, &sum.narrow, m, len);
        let mut wires = parts(plan, drawn, false, m, sum.own);
        spread(&mut wires, 0, &run, (m, len), 0, len);
        keep_words(plan, wires, sum.own, store);
    } else {
        finish_primes(plan, len, drawn, sum, store);
    }
}

fn finish_primes(plan: &Plan, len: usize, drawn: &[usize], sum: &Sums, store: &mut Store) {
    let (mut run, mut wires) = (Zeroizing::new(vec![0; 2 * len]), parts(plan, drawn, false, 1, sum.own));
    for w in 0..2 * len {
        run[w] = numbers::reduce(sum.wide[w]);
    }
    spread(&mut wires, 0, &run, (1, len), 0, len);
    while let Some(p) = wires.pop() {
        store.points[p.wire] = of_primes(plan.nodes[p.wire].ring, p.points);
        if sum.own {
            store.values[p.wire] = of_primes(plan.nodes[p.wire].ring, p.values);
        }
    }
}

/// The weights modulo P of all held sets, or nothing if no region reads them.
fn primes(keys: &Keys, plan: &Plan, all: &[usize]) -> Vec<u64> {
    let mut used = false;
    for i in 0..all.len() {
        used |= plan.regions[all[i]].unit == Unit::Prime;
    }
    if used { Primes::new(keys).all(&keys.sets) } else { Vec::new() }
}

/// Draws these regions. The caller wipes the stack.
pub fn draw(
    keys: &Keys,
    plan: &Plan,
    span: &Span,
    drawn: &[Vec<usize>],
    streams: &[Kappa],
    reader: &mut Reader,
    store: &mut Store,
) {
    let (all, from, to) = (&span.0, span.1, span.2);
    let (weights, primes, mut sums) = (Weights::new(keys), primes(keys, plan, all), Vec::new());
    for i in 0..all.len() {
        sums.push(room(keys, &plan.regions[all[i]]));
    }
    let mut y = Zeroizing::new(vec![0u32; 4 * BLOCKS]);
    let mut held = Held(Zeroizing::new(vec![0u64; 2 * (to - from)]));
    for at in 0..keys.sets.len() {
        let (set, key) = (keys.sets[at], &streams[at]);
        let residue = weights.residue(set);
        reader.pour(key, from, to - from, &mut held);
        for i in 0..all.len() {
            let region = &plan.regions[all[i]];
            let (first, len) = (2 * (region.start - from), region.unit.bytes(region.len).div_ceil(8));
            if !region.family.holds(set) {
            } else if region.unit == Unit::Word {
                let into = weights.small(set, region.slot) * len;
                add_words(&mut sums[i].narrow[into..into + len], &held.0[first..first + len]);
            } else if region.unit == Unit::String {
                let (words, long) = (&held.0[first..first + len], keys.terms.long);
                add_strings(&mut sums[i], words, &mut y, residue, long, key, 4 * region.start);
            } else {
                add_primes(
                    &mut sums[i],
                    &mut held.0[first..first + len],
                    primes[at],
                    keys,
                    key,
                    4 * region.start,
                );
            }
        }
        for i in 0..if (at + 1).is_multiple_of(SPAN) { all.len() } else { 0 } {
            lower(&plan.regions[all[i]], &mut sums[i]);
        }
    }
    for i in 0..all.len() {
        finish(plan, &plan.regions[all[i]], &drawn[all[i]], &sums[i], store);
    }
}

fn add_primes(sum: &mut Sums, words: &mut [u64], weight: u64, keys: &Keys, key: &Kappa, at: usize) {
    numbers::mend(keys, key, at, words);
    numbers::add_strings(&mut sum.wide, words, weight, sum.own);
}
