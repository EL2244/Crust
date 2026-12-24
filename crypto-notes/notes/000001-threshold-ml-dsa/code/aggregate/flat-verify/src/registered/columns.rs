//! The columns of tree 0 in the registered form (moraine-flat.md, section 8, "Rows" and "Columns").
use super::RING_COLUMNS;
use crate::fq::subq;
use crate::keys::Key;
use crate::mldsa;
use crate::mldsa::K;
use crate::mldsa::L;
use crate::mldsa::Poly;
use crate::run::Runner;
use alloc::boxed::Box;
use alloc::vec::Vec;

#[cfg(any(test, not(feature = "vector")))]
#[cfg_attr(feature = "vector", allow(dead_code, reason = "tests use a part"))]
pub(super) mod plain;
#[cfg(not(feature = "vector"))]
pub use plain::Columns;
#[cfg(feature = "vector")]
mod quick;
#[cfg(feature = "vector")]
pub use quick::{Columns, QUARTERS};

/// Whether an index holds a key whose matrix is not short. The other indices are absent.
fn present(keys: &[Box<Key>], index: usize) -> bool {
    index < keys.len() && !keys[index].has_short_matrix()
}
/// The nibbles of tr, low nibble first, at the places below 128.
fn nibbles_of(tr: &[u8; 64]) -> Poly {
    let mut row = [0; mldsa::N];
    for u in 0..128 {
        row[u] = (tr[u / 2] >> (4 * (u % 2)) & 15) as u32
    }
    row
}
/// Row 36: the NTT of the nibbles of tr, or of the value 16 at each u < 128 for an absent index.
fn nibble_row(keys: &[Box<Key>], index: usize) -> Poly {
    let mut row = [0; mldsa::N];
    if present(keys, index) {
        row = nibbles_of(&keys[index].tr)
    } else {
        row[..128].copy_from_slice(&[16; 128])
    }
    mldsa::ntt(&mut row);
    row
}
/// Row 36 of each of 2^n indices.
fn nibble_rows(keys: &[Box<Key>], n: usize, run: &impl Runner) -> Vec<Poly> {
    spread!(run, 1 << n, |index| nibble_row(keys, index))
}
/// The coefficient of a column at place l of an index.
fn coefficient(keys: &[Box<Key>], nibbles: &[Poly], column: usize, index: usize, l: usize) -> u64 {
    // Column 4 c + h holds row c at coefficient 64 h + l.
    let (row, i) = (column / 4, 64 * (column % 4) + l);
    if row == K * (L + 1) {
        nibbles[index][i] as u64
    } else if !present(keys, index) {
        0
    } else if row < K * L {
        keys[index].value(row / L, row % L, i) as u64
    } else if column < RING_COLUMNS {
        // Rows 30 to 35 negate the value that the key holds after its matrix entries.
        subq(0, keys[index].value(row - K * L, L, i)) as u64
    } else {
        // The columns mod p hold a, then b, of the key's matrix, each at coefficient 64 h + l.
        let h = column - RING_COLUMNS;
        keys[index].matrix_value(h / 64, 64 * (h % 64) + l)
    }
}

#[cfg(test)]
mod absent;
