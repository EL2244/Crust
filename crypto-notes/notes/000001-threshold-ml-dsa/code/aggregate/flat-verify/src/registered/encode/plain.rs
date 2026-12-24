//! The encoding one column and one coset at a time, on least residues.
use super::BLOCK;
use super::BLOCKS;
use super::P;
use super::Q;
use super::mul;
use super::point;
use super::pow;
use crate::oracle::Start;
use crate::registered::COLUMNS;
use crate::registered::COSETS;
use crate::registered::LEAF_WORDS;
use crate::registered::LOG_COSET;
use crate::registered::LOG_PLACES;
use crate::registered::RING_COLUMNS;
use crate::registered::TREE;
use crate::registered::columns::plain::Columns;
use crate::registered::field;
use crate::run::Runner;
use crate::transcript::Digest;
use crate::tree;
use alloc::vec;
use alloc::vec::Vec;

/// Positions in a coset.
const COSET: usize = 1 << LOG_COSET;

/// The sum a + b mod M, for a below M and b at most M.
fn add<const M: u64>(a: u64, b: u64) -> u64 {
    let sum = a + b;
    if sum < M { sum } else { sum - M }
}
/// x^(2^b) at the first point x of each range of 2^(b + 1) positions in coset k.
fn layer_factors<const M: u64>(k: usize, b: usize) -> Vec<u64> {
    let mut factors = Vec::new();
    for j in 0..COSET >> (b + 1) {
        factors.push(pow::<M>(point::<M>((COSET * k + (j << (b + 1))) as u32), 1 << b))
    }
    factors
}
/// Entry b holds the factors of the ranges of 2^(b + 1) positions.
fn factors<const M: u64>(k: usize) -> Vec<Vec<u64>> {
    let mut all = Vec::new();
    for b in 0..LOG_COSET {
        all.push(layer_factors::<M>(k, b))
    }
    all
}
/// One step of Horner's rule: a times `step`, plus the coefficients from `first` on.
fn fold_in<const M: u64>(a: &mut [u64], column: &[u64], first: usize, step: u64) {
    for r in 0..COSET {
        let next = if first + r < column.len() { column[first + r] } else { 0 };
        a[r] = add::<M>(mul::<M>(a[r], step), next)
    }
}
/// A column modulo x^8,192 - step.
fn folded<const M: u64>(column: &[u64], step: u64) -> Vec<u64> {
    let (mut a, runs) = (vec![0; COSET], column.len().div_ceil(COSET));
    for j in 0..runs {
        fold_in::<M>(&mut a, column, COSET * (runs - 1 - j), step)
    }
    a
}
/// Reduces the 2 m coefficients from `first` on modulo x^m - s, into the first half, and x^m + s, into the second.
fn split<const M: u64>(a: &mut [u64], first: usize, m: usize, s: u64) {
    for i in first..first + m {
        let (low, high) = (a[i], mul::<M>(a[i + m], s));
        a[i] = add::<M>(low, high);
        a[i + m] = add::<M>(low, M - high)
    }
}
/// Splits each range of 2^(b + 1) positions.
fn layer<const M: u64>(a: &mut [u64], b: usize, factors: &[u64]) {
    for j in 0..factors.len() {
        split::<M>(a, j << (b + 1), 1 << b, factors[j])
    }
}
/// A column's value at each point of a coset, where x^8,192 is `step`.
fn values<const M: u64>(column: &[u64], step: u64, factors: &[Vec<u64>]) -> Vec<u64> {
    let mut a = folded::<M>(column, step);
    for j in 0..LOG_COSET {
        let b = LOG_COSET - 1 - j;
        layer::<M>(&mut a, b, &factors[b])
    }
    a
}
/// Adds the values of the columns from `first` up to `end`, which are read mod M, on coset k.
fn push_values<const M: u64>(out: &mut Vec<Vec<u64>>, columns: &Columns, first: usize, end: usize, k: usize) {
    let step = pow::<M>(point::<M>((COSET * k) as u32), COSET as u64);
    let factors = factors::<M>(k);
    for c in first..end {
        out.push(values::<M>(columns.column(c), step, &factors))
    }
}
/// Entry y of entry c is the value of column c at position 8,192 k + y. The last coset holds zeros.
pub fn coset_values(columns: &Columns, k: usize) -> Vec<Vec<u64>> {
    if k >= COSETS {
        return vec![vec![0; COSET]; COLUMNS];
    }
    let mut out = Vec::new();
    push_values::<Q>(&mut out, columns, 0, RING_COLUMNS, k);
    push_values::<P>(&mut out, columns, RING_COLUMNS, COLUMNS, k);
    out
}
/// The row at place y of a coset, with each column's value in its field.
pub fn row(values: &[Vec<u64>], y: usize) -> [u64; LEAF_WORDS] {
    let mut row = [0; LEAF_WORDS];
    for c in 0..COLUMNS {
        // No field starts in the last word.
        let at = field(c).0;
        let wide = (values[c][y] as u128) << (at % 64);
        row[at / 64] |= wide as u64;
        row[at / 64 + 1] |= (wide >> 64) as u64
    }
    row
}
/// The words of the 64 rows of a block in a coset.
fn rows(values: &[Vec<u64>], block: usize) -> Vec<u64> {
    let mut words = Vec::with_capacity(BLOCK * LEAF_WORDS);
    for t in 0..BLOCK {
        words.extend_from_slice(&row(values, BLOCK * block + t))
    }
    words
}
/// The digest above the rows of a block whose first position is `first`.
fn block_digest(start: &Start, first: usize, words: &[u64]) -> Digest {
    let mut level = tree::leaves_from(start, TREE, first, words, LEAF_WORDS);
    for height in 1..LOG_PLACES + 1 {
        level = tree::parents_of(start, TREE, height, first >> height, &level)
    }
    level[0]
}
/// The digests above the blocks of coset k.
pub fn coset_digests(start: &Start, columns: &Columns, k: usize) -> Vec<Digest> {
    let (values, mut digests) = (coset_values(columns, k), Vec::new());
    for block in 0..BLOCKS {
        digests.push(block_digest(start, COSET * k + BLOCK * block, &rows(&values, block)))
    }
    digests
}
/// The lists one after another.
fn chained(lists: &[Vec<Digest>]) -> Vec<Digest> {
    let mut all = Vec::new();
    for i in 0..lists.len() {
        all.extend_from_slice(&lists[i])
    }
    all
}
/// The digests of tree 0 at the height of blocks.
pub fn block_level(start: &Start, columns: &Columns, run: &impl Runner) -> Vec<Digest> {
    let cosets = spread!(run, COSETS + 1, |k| coset_digests(start, columns, k));
    chained(&cosets)
}
