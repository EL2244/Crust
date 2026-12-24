//! The columns packed in pieces, since every coset reads all of them.
use super::coefficient;
use super::nibble_rows;
use crate::keys::Key;
use crate::registered::COLUMNS;
use crate::registered::LOG_PLACES;
use crate::registered::MAX_KEYS;
use crate::registered::RING_COLUMNS;
use crate::run::Runner;
use crate::words::Words;
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

/// Bytes of a piece mod q: sixteen coefficients of one index, three bytes each.
const RING_PIECE: usize = 48;
/// Bytes of a piece mod p: the low five bytes of each of sixteen values, then one byte of top bits for each eight.
const DIGEST_PIECE: usize = 82;
/// The count of pieces of one index in a column.
pub const QUARTERS: usize = (1 << LOG_PLACES) / 16;
/// Spare bytes after the last piece, since the readers load 64 bytes at a time.
const SPARE: usize = 64;

/// The columns of tree 0. Column c holds its pieces by quarter, then by index.
pub struct Columns {
    /// The log of the count of indices.
    n: usize,
    /// The packed bytes of each column, in column order.
    bytes: Vec<Box<[u8]>>,
}
/// The 64 bytes of a column from at on.
#[inline(always)]
fn window(bytes: &[u8], at: usize) -> &[u8; 64] {
    let window = bytes[at..].first_chunk();
    window.expect("a piece lies inside its column, which ends in spare bytes")
}
impl Columns {
    /// The columns of 2^n indices. Indices past the keys, and those whose key has a short matrix, are absent.
    pub fn new(keys: &[Box<Key>], n: usize, run: &impl Runner) -> Self {
        let nibbles = nibble_rows(keys, n, run);
        Self::from_values(n, |c, index, l| coefficient(keys, &nibbles, c, index, l), run)
    }
    /// The columns with value(c, index, l) in column c at x^(l + 64 index). The values must be reduced, and n must lie
    /// from 6 to 14.
    pub fn from_values(
        n: usize,
        value: impl Fn(usize, usize, usize) -> u64 + Sync,
        run: &impl Runner,
    ) -> Self {
        assert!((LOG_PLACES..=MAX_KEYS.ilog2() as usize).contains(&n));
        let column = |c: usize| {
            let ring = c < RING_COLUMNS;
            let piece = if ring { RING_PIECE } else { DIGEST_PIECE };
            let mut bytes = vec![0; ((piece * QUARTERS) << n) + SPARE];
            for index in 0..1 << n {
                for l in 0..1 << LOG_PLACES {
                    let x = value(c, index, l).to_le_bytes();
                    let (bytes, l) = (&mut bytes[piece * ((l / 16) << n | index)..], l % 16);
                    if ring {
                        bytes[3 * l..][..3].copy_from_slice(&x[..3])
                    } else {
                        // A value below p has at most bit 40 above its low five bytes, so one bit a value suffices.
                        bytes[5 * l..][..5].copy_from_slice(&x[..5]);
                        bytes[80 + l / 8] |= x[5] << (l % 8)
                    }
                }
            }
            bytes.into_boxed_slice()
        };
        Self { n, bytes: run.map(COLUMNS, column) }
    }
    /// n, where the columns have 2^n indices.
    pub fn log_indices(&self) -> usize {
        self.n
    }
    /// The sixteen coefficients of an index at the places from 16 quarter on, in column c mod q.
    #[inline(always)]
    pub fn ring<W: Words>(&self, r: W::Reader, c: usize, quarter: usize, index: usize) -> [W; 2] {
        W::threes(r, window(&self.bytes[c], RING_PIECE * (quarter << self.n | index)))
    }
    /// The same in a column mod p, where c is the column's number among all columns.
    #[inline(always)]
    pub fn digest<W: Words>(&self, r: W::Reader, c: usize, quarter: usize, index: usize) -> [W; 2] {
        let at = DIGEST_PIECE * (quarter << self.n | index);
        // The second window starts at value 8, so its bytes 40 and 41 are the two bytes of top bits.
        let (low, high) = (window(&self.bytes[c], at), window(&self.bytes[c], at + 40));
        [W::fives(r, low, high[40]), W::fives(r, high, high[41])]
    }
}
