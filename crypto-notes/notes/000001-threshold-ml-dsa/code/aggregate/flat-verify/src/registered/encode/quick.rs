//! The encoding on eight lanes, down to blocks and then inside each block.
//! Values are read mod 2^52, as the products read them. A sum over indices stays below 2^51 + 2^43.
//! Each layer moves a value by less than 3 M, and an offset of 3 M a layer keeps differences above zero.
use super::BLOCK;
use super::BLOCKS;
use super::P;
use super::Q;
use super::base;
use super::mul;
use super::pow;
use crate::hash::Eight;
use crate::hash::Wide;
use crate::oracle::Start;
use crate::registered::COLUMNS;
use crate::registered::COSETS;
use crate::registered::Columns;
use crate::registered::LEAF_WORDS;
use crate::registered::LOG_COSET;
use crate::registered::LOG_PLACES;
use crate::registered::RING_COLUMNS;
use crate::registered::TREE;
use crate::registered::columns::QUARTERS;
use crate::registered::field;
use crate::run::Runner;
use crate::transcript::DIGEST;
use crate::transcript::Digest;
use crate::tree;
use crate::words::Best;
use crate::words::LOW;
use crate::words::Words;
use aggregate_hash::frame::tree_tail;
use aggregate_hash::tree_call_from;
use alloc::vec;
use alloc::vec::Vec;
use core::array::from_fn;

/// A factor w below M with Shoup's quotient, which is at most two below 2^52 w / M.
#[derive(Clone, Copy)]
struct Factor<T>(T, T);
impl Factor<u64> {
    /// The factor w with its quotient.
    fn new<const M: u64>(w: u64) -> Self {
        let bits = const { M.ilog2() + 1 };
        let inverse = const { (1u128 << (53 + M.ilog2())) / M as u128 };
        Self(w, ((w as u128 * inverse) >> bits) as u64)
    }
    /// The same factor in every lane.
    #[inline(always)]
    fn splat<W: Words>(self) -> Factor<W> {
        Factor(W::splat(self.0), W::splat(self.1))
    }
}
/// low - high M, which ends a product or a sum of products.
#[inline(always)]
fn settle<W: Words, const M: u64>(low: W, high: W) -> W {
    low.mac_low(high, W::splat((1 << 52) - M))
}
/// A congruent value below 2 M.
#[inline(always)]
fn shrink<W: Words, const M: u64>(a: W) -> W {
    settle::<W, M>(a, W::splat(0).mac_high(a, W::splat((1 << 52) / M)))
}
/// (a + w b, a - w b), with w b taken below 3 M.
#[inline(always)]
fn butterfly<W: Words, const M: u64>(a: W, b: W, w: Factor<W>) -> (W, W) {
    let zero = W::splat(0);
    let t = settle::<W, M>(zero.mac_low(b, w.0), zero.mac_high(b, w.1));
    (a.add(t), a.sub(t))
}
/// Three layers on eight entries. w(1) serves the first layer, w(2) and w(3) the second, and w(4) to w(7) the third.
#[inline(always)]
fn three_layers<W: Words, const M: u64>(v: &mut [W; 8], w: impl Fn(usize) -> Factor<W>) {
    // The list is written out so that the entries stay in registers.
    macro_rules! pairs {
        ($($a:literal $b:literal $w:literal),*) => { $((v[$a], v[$b]) = butterfly::<W, M>(v[$a], v[$b], w($w));)* };
    }
    pairs!(0 4 1, 1 5 1, 2 6 1, 3 7 1, 0 2 2, 1 3 2, 4 6 3, 5 7 3, 0 1 4, 2 3 5, 4 5 6, 6 7 7);
}

/// The factors s of the ranges of one coset k: range j of 2 m positions has s = base^(k m) root^brv12(j).
struct Coset<'a, const M: u64> {
    /// The powers of the root, shared by all cosets.
    roots: &'a Roots<M>,
    /// base^(k 2^b) for b from 0 to LOG_COSET.
    shifts: [u64; LOG_COSET + 1],
}
/// Entry j is root^brv12(j), for the root of order 2^LOG_COSET.
struct Roots<const M: u64>(Vec<u64>);
impl<const M: u64> Roots<M> {
    /// The table of powers mod M.
    fn new() -> Self {
        let mut t = vec![1];
        for b in (0..LOG_COSET - 1).rev() {
            let step = pow::<M>(base(M), (M - 1) >> LOG_COSET << b);
            t.extend_from_within(..);
            let half = t.len() / 2;
            t[half..].iter_mut().for_each(|x| *x = mul::<M>(*x, step))
        }
        Self(t)
    }
    /// The factors of coset k.
    fn coset(&self, k: usize) -> Coset<'_, M> {
        let mut shifts = [pow::<M>(base(M), k as u64); LOG_COSET + 1];
        for b in 1..=LOG_COSET {
            shifts[b] = mul::<M>(shifts[b - 1], shifts[b - 1])
        }
        Coset { roots: self, shifts }
    }
}
/// The factors inside one block. The first three layers pair whole vectors. The last three have one range in each lane.
struct InBlock<W> {
    /// The factors of the first three layers, one for all lanes.
    across: [Factor<u64>; 8],
    /// The factors of the last three layers, one range a lane.
    within: [Factor<W>; 8],
}
impl<const M: u64> Coset<'_, M> {
    /// s for range j of 2 m positions, with m = 2^b.
    fn factor(&self, b: usize, j: usize) -> Factor<u64> {
        Factor::new::<M>(mul::<M>(self.shifts[b], self.roots.0[j]))
    }
    /// Entry i of a list of factors for the layers below range 'range' of 2^log positions: entry 1 splits that range,
    /// entries 2 and 3 split its halves, and so on. Entry 0 is not used.
    fn below(&self, log: usize, range: usize, i: usize) -> Factor<u64> {
        let layer = i.max(1).ilog2() as usize;
        self.factor(log - 1 - layer, (range << layer) + i.max(1) - (1 << layer))
    }
    /// The factors inside a block of this coset.
    fn in_block<W: Words>(&self, block: usize) -> InBlock<W> {
        let within = |i| {
            let f: [_; 8] = from_fn(|lane| self.below(3, 8 * block + lane, i));
            Factor(W::load(&f.map(|f| f.0)), W::load(&f.map(|f| f.1)))
        };
        InBlock { across: from_fn(|i| self.below(LOG_PLACES, block, i)), within: from_fn(within) }
    }
    /// x^64 at the points of a block.
    fn block_power(&self, block: usize) -> u64 {
        let s = self.factor(LOG_PLACES, block / 2).0;
        if block.is_multiple_of(2) { s } else { M - s }
    }
}
/// Entry i holds the i-th powers of G values.
fn powers<const M: u64, const G: usize>(x: [u64; G], count: usize) -> Vec<[Factor<u64>; G]> {
    let mut power = [1; G];
    let next = |_| {
        let this = power.map(Factor::new::<M>);
        power = from_fn(|g| mul::<M>(power[g], x[g]));
        this
    };
    (0..count).map(next).collect()
}

/// For each g, the sum over i of `w[i][g]` read(i), with the offset for all layers. `w[0]` holds ones, and w has at most
/// 1,024 entries.
#[inline(always)]
fn fold<W: Words, const M: u64, const G: usize>(
    read: impl Fn(usize) -> [W; 2],
    w: &[[Factor<u64>; G]],
) -> [[W; 2]; G] {
    let (mut low, mut high) = ([read(0); G], [[W::splat(0); 2]; G]);
    for (i, w) in w.iter().enumerate().skip(1) {
        let x = read(i);
        for g in 0..G {
            for h in 0..2 {
                low[g][h] = low[g][h].mac_low(x[h], W::splat(w[g].0));
                if M == P {
                    high[g][h] = high[g][h].mac_high(x[h], W::splat(w[g].1))
                } else if i % 32 == 0 {
                    // Products mod q have 46 bits, so 32 of them fit without a quotient.
                    low[g][h] = shrink::<W, M>(low[g][h])
                }
            }
        }
    }
    for g in 0..G {
        for h in 0..2 {
            if M == P {
                low[g][h] = settle::<W, M>(low[g][h], high[g][h])
            }
            low[g][h] = low[g][h].add(W::splat(3 * M * LOG_COSET as u64))
        }
    }
    low
}
/// A block's values as least residues from its 64 coefficients, eight a vector. Lane e of entry t is at position 8 e + t.
#[inline(always)]
fn values<W: Words, S: Eight, const M: u64>(mut v: [W; 8], f: &InBlock<W>) -> [W; 8] {
    three_layers::<W, M>(&mut v, |i| f.across[i].splat());
    let mut rows = [S::join([0; 8]); 8];
    for (row, x) in rows.iter_mut().zip(v) {
        *row = S::join(x.words())
    }
    for (x, row) in v.iter_mut().zip(S::transpose(rows)) {
        *x = W::load(&S::split(row))
    }
    three_layers::<W, M>(&mut v, |i| f.within[i]);
    for x in &mut v {
        let y = shrink::<W, M>(*x).and(W::splat(LOW));
        *x = y.min(y.sub(W::splat(M)))
    }
    v
}
/// The leaves of a block: lane e of `[k][t]` is word k of the leaf at position 8 e + t.
type Leaves<W> = [[W; 8]; LEAF_WORDS];
/// Writes a column's values into their field. The columns must come in order, since a word's first write clears it.
#[inline(always)]
fn put<W: Words>(leaves: &mut Leaves<W>, column: usize, v: &[W; 8]) {
    let (at, bits) = field(column);
    let (word, shift) = (at / 64, at % 64);
    if shift == 0 {
        leaves[word] = *v;
        return;
    }
    for (x, v) in leaves[word].iter_mut().zip(v) {
        *x = x.or(v.shl(shift))
    }
    if shift + bits > 64 {
        for (x, v) in leaves[word + 1].iter_mut().zip(v) {
            *x = v.shr(64 - shift)
        }
    }
}
/// Column c's coefficients at one quarter of an index: the key's rows mod q, or its matrix mod p.
#[inline(always)]
fn piece<W: Words, const M: u64>(
    columns: &Columns,
    r: W::Reader,
    c: usize,
    quarter: usize,
    index: usize,
) -> [W; 2] {
    if M == Q { columns.ring(r, c, quarter, index) } else { columns.digest(r, c, quarter, index) }
}

/// The columns mod M on G cosets at once, which share each read of the columns.
fn encode<W: Words, S: Eight, const M: u64, const G: usize>(
    columns: &Columns,
    cosets: [Coset<M>; G],
    leaves: &mut [Leaves<W>],
) {
    // The indices fold onto 'rows' rows. A list with fewer indices than blocks starts from copies of them, some layers
    // down.
    let indices = 1usize << columns.log_indices();
    let rows = indices.min(BLOCKS);
    let weights = powers::<M, G>(from_fn(|g| cosets[g].shifts[LOG_COSET]), indices / rows);
    let factors = cosets.each_ref().map(|coset| {
        let across: Vec<_> = (0..BLOCKS).map(|i| coset.below(LOG_COSET, 0, i)).collect();
        let blocks: Vec<InBlock<W>> = (0..BLOCKS).map(|b| coset.in_block(b)).collect();
        (across, blocks)
    });
    let (reader, mut work) = (W::reader(), vec![[[[W::splat(0); 2]; BLOCKS]; QUARTERS]; G]);
    let range = if M == Q { 0..RING_COLUMNS } else { RING_COLUMNS..COLUMNS };
    for c in range {
        for quarter in 0..QUARTERS {
            for row in 0..rows {
                let read = |i| piece::<W, M>(columns, reader, c, quarter, row + rows * i);
                for (work, x) in work.iter_mut().zip(fold::<W, M, G>(read, &weights)) {
                    work[quarter][row] = x
                }
            }
            for (work, (across, _)) in work.iter_mut().zip(&factors) {
                let work = &mut work[quarter];
                for copy in 1..BLOCKS / rows {
                    work.copy_within(..rows, copy * rows)
                }
                // Down to blocks, each step adds multiples of one index's 64 coefficients to another's.
                let mut half = rows / 2;
                while half >= 1 {
                    let factors = &across[BLOCKS / (2 * half)..];
                    for (range, w) in work.chunks_exact_mut(2 * half).zip(factors) {
                        let ((low, high), w) = (range.split_at_mut(half), w.splat());
                        let pairs = low.as_flattened_mut().iter_mut();
                        for (a, b) in pairs.zip(high.as_flattened_mut()) {
                            (*a, *b) = butterfly::<W, M>(*a, *b, w)
                        }
                    }
                    half /= 2
                }
            }
        }
        let each = work.iter().zip(&factors);
        for ((work, (_, blocks)), leaves) in each.zip(leaves.as_chunks_mut::<BLOCKS>().0) {
            for (b, (f, leaves)) in blocks.iter().zip(leaves).enumerate() {
                let v = from_fn(|i| work[i / 2][b][i % 2]);
                put(leaves, c, &values::<W, S, M>(v, f))
            }
        }
    }
}
/// Eight calls of one height, one a lane. Lane e has the index first + step e.
#[inline(always)]
fn eight_calls<S: Eight>(
    start: &Start,
    height: u8,
    (first, step): (usize, usize),
    width: usize,
    get: impl Fn(usize) -> S::W,
) -> [S::W; DIGEST] {
    let position = |lane: usize| (first + step * lane) as u32;
    let tails = S::join(from_fn(|lane| tree_tail(TREE, height, position(lane))));
    tree_call_from(&S::default(), start, width, &get, tails)
}
/// The eight digests at height 3 above the leaves of a block, whose number counts from the tree's first.
fn low_nodes<W: Words, S: Eight>(start: &Start, leaves: &Leaves<W>, block: usize) -> [Digest; 8] {
    let mut level = [[S::join([0; 8]); DIGEST]; 8];
    for (t, node) in level.iter_mut().enumerate() {
        let word = |k: usize| S::join(leaves[k][t].words());
        *node = eight_calls::<S>(start, 0, (BLOCK * block + t, 8), LEAF_WORDS, word)
    }
    for height in 1..=3 {
        for t in 0..8 >> height {
            let pair = [level[2 * t], level[2 * t + 1]];
            let place = (((BLOCK * block) >> height) + t, 8 >> height);
            let word = |k: usize| pair[k / DIGEST][k % DIGEST];
            level[t] = eight_calls::<S>(start, height, place, 2 * DIGEST, word)
        }
    }
    let words = level[0].map(S::split);
    from_fn(|lane| from_fn(|k| words[k][lane]))
}
/// Tree 0's digests at the height of blocks, for groups of G cosets, each call starting from `start`. Group i holds the
/// cosets from G i on. The leaves of one group, 8.9 MB a coset, are all that it holds of the codeword.
pub fn block_digests<W: Words, S: Eight, const G: usize>(
    start: &Start,
    columns: &Columns,
    groups: core::ops::Range<usize>,
) -> Vec<Digest> {
    let (ring, digest) = (Roots::<Q>::new(), Roots::<P>::new());
    let zero = [[W::splat(0); 8]; LEAF_WORDS];
    let mut leaves = vec![zero; G * BLOCKS];
    let mut out = Vec::with_capacity(groups.len() * G * BLOCKS);
    for first in groups.map(|i| G * i) {
        encode::<W, S, Q, G>(columns, from_fn(|g| ring.coset(first + g)), &mut leaves);
        encode::<W, S, P, G>(columns, from_fn(|g| digest.coset(first + g)), &mut leaves);
        // Cosets from COSETS on hold zero words.
        let valued = (COSETS.saturating_sub(first) * BLOCKS).min(leaves.len());
        leaves[valued..].fill(zero);
        let blocks = leaves.iter().zip(first * BLOCKS..);
        let mut level: Vec<_> = blocks.flat_map(|(l, b)| low_nodes::<W, S>(start, l, b)).collect();
        for height in 4..=LOG_PLACES {
            level = tree::parents_of(start, TREE, height, first << LOG_COSET >> height, &level)
        }
        out.extend(level)
    }
    out
}

/// Cosets in one job of `block_level`. Each job allocates its rows once.
const JOB: usize = 8;
/// The digests of tree 0 at the height of blocks. In the class n = 10 a job reads the columns for two cosets at once,
/// and the other classes read them for one.
pub fn block_level(start: &Start, columns: &Columns, run: &impl Runner) -> Vec<Digest> {
    let job = |i: usize| match columns.log_indices() {
        10 => block_digests::<Best, Wide, 2>(start, columns, JOB / 2 * i..JOB / 2 * (i + 1)),
        _ => block_digests::<Best, Wide, 1>(start, columns, JOB * i..JOB * (i + 1)),
    };
    run.map((COSETS + 1) / JOB, job).concat()
}

/// Blocks that share each read of a column, as many as the registers hold.
const SHARE: usize = 3;
/// Indices that one fold sums, so that their pieces stay in the cache for all blocks. Horner's rule joins the runs.
const RUN: usize = 256;
/// What the columns mod M need for a list of blocks.
struct ForBlocks<W> {
    /// For each group of blocks, the powers of x^64 for the indices of a run, and then the power that steps over a run.
    /// Where one run holds all indices, that power meets only a sum of zero.
    weights: Vec<Vec<[Factor<u64>; SHARE]>>,
    /// The factors inside each block.
    factors: Vec<InBlock<W>>,
}
impl<W: Words> ForBlocks<W> {
    /// The weights and factors for the blocks, numbered from the tree's first, of a list with `indices` indices.
    fn new<const M: u64>(blocks: &[u32], indices: usize, run: &impl Runner) -> Self {
        let roots = Roots::<M>::new();
        let split = |b: u32| (roots.coset(b as usize / BLOCKS), b as usize % BLOCKS);
        let group = |i: usize| {
            let power = |g: usize| split(blocks[(SHARE * i + g).min(blocks.len() - 1)]);
            let x = from_fn(|g| power(g).0.block_power(power(g).1));
            powers::<M, SHARE>(x, indices.min(RUN) + 1)
        };
        let inside = |i: usize| split(blocks[i]).0.in_block(split(blocks[i]).1);
        Self { weights: run.map(blocks.len().div_ceil(SHARE), group), factors: run.map(blocks.len(), inside) }
    }
    /// Column c's values in each block.
    fn column<S: Eight, const M: u64>(&self, columns: &Columns, c: usize) -> Vec<[W; 8]> {
        let (reader, mut sums) = (W::reader(), vec![[W::splat(0); 8]; self.factors.len()]);
        let runs = (0..1 << columns.log_indices()).step_by(RUN).rev();
        for (quarter, first) in (0..QUARTERS).flat_map(|q| runs.clone().map(move |i| (q, i))) {
            for (sums, w) in sums.chunks_mut(SHARE).zip(&self.weights) {
                let (w, step) = (&w[..w.len() - 1], w[w.len() - 1]);
                let read = |i| piece::<W, M>(columns, reader, c, quarter, first + i);
                let run = fold::<W, M, SHARE>(read, w);
                for ((sum, x), step) in sums.iter_mut().zip(run).zip(step) {
                    for (sum, x) in sum[2 * quarter..].iter_mut().zip(x) {
                        // The offset in the higher runs' sum is a multiple of M, so the product drops it.
                        *sum = butterfly::<W, M>(x, *sum, step.splat()).0
                    }
                }
            }
        }
        let each = sums.iter().zip(&self.factors);
        each.map(|(v, f)| values::<W, S, M>(*v, f)).collect()
    }
}
/// The 64 leaves of tree 0 in each block of a list. A block's number counts from the tree's first, and those of the
/// last coset give zeros.
pub fn leaves<W: Words, S: Eight>(
    columns: &Columns,
    blocks: &[u32],
    run: &impl Runner,
) -> Vec<Vec<[u64; LEAF_WORDS]>> {
    let indices = 1 << columns.log_indices();
    let ring = ForBlocks::<W>::new::<Q>(blocks, indices, run);
    let digest = ForBlocks::<W>::new::<P>(blocks, indices, run);
    // The columns mod p cost more, so they start first.
    let values = run.map(COLUMNS, |i| match COLUMNS - 1 - i {
        c if c < RING_COLUMNS => ring.column::<S, Q>(columns, c),
        c => digest.column::<S, P>(columns, c),
    });
    run.map(blocks.len(), |b| {
        let mut leaves = [[W::splat(0); 8]; LEAF_WORDS];
        if (blocks[b] as usize) < COSETS * BLOCKS {
            for (c, column) in values.iter().rev().enumerate() {
                put(&mut leaves, c, &column[b])
            }
        }
        let leaf = |x: usize| from_fn(|k| leaves[k][x % 8].words()[x / 8]);
        (0..BLOCK).map(leaf).collect()
    })
}

#[cfg(test)]
mod tests;
