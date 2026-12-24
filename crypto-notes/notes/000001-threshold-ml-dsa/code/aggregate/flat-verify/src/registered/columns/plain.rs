//! The columns as lists of coefficients, one word each.
use super::coefficient;
use super::nibble_rows;
use crate::keys::Key;
use crate::mldsa::Poly;
use crate::registered::COLUMNS;
use crate::registered::LOG_PLACES;
use crate::run::Runner;
use alloc::boxed::Box;
use alloc::vec::Vec;

/// The columns of tree 0. Entry z of a column is its coefficient at x^z.
pub struct Columns {
    /// The coefficients of each column, in column order.
    values: Vec<Vec<u64>>,
}
/// The 2^(n + 6) coefficients of column c.
fn column(keys: &[Box<Key>], nibbles: &[Poly], n: usize, c: usize) -> Vec<u64> {
    let mut values = Vec::with_capacity(1 << (n + LOG_PLACES));
    for z in 0..1 << (n + LOG_PLACES) {
        values.push(coefficient(keys, nibbles, c, z >> LOG_PLACES, z % (1 << LOG_PLACES)))
    }
    values
}
impl Columns {
    /// The columns of 2^n indices. Indices past the keys, and those whose key has a short matrix, are absent.
    pub fn new(keys: &[Box<Key>], n: usize, run: &impl Runner) -> Self {
        let nibbles = nibble_rows(keys, n, run);
        Self { values: spread!(run, COLUMNS, |c| column(keys, &nibbles, n, c)) }
    }
    /// The columns with value(c, index, l) in column c at x^(l + 64 index). The values must be reduced.
    pub fn from_values(
        n: usize,
        value: impl Fn(usize, usize, usize) -> u64 + Sync,
        run: &impl Runner,
    ) -> Self {
        let at = |c, z: usize| value(c, z >> LOG_PLACES, z % (1 << LOG_PLACES));
        let column = |c| (0..1 << (n + LOG_PLACES)).map(|z| at(c, z)).collect();
        Self { values: spread!(run, COLUMNS, |c| column(c)) }
    }
    /// The coefficients of column c.
    pub fn column(&self, c: usize) -> &[u64] {
        &self.values[c]
    }
}
