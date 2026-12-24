//! The claims that the product trees take and give, and the bit matrices that they run over: Dense and Bottom
//! of aggregate-inner-proof.md, section 1. This module re-exports the schedule of the layers from
//! circuits::lattice::claims. The provers in dense/ write out the order of the rounds themselves.

pub use circuits::lattice::claims::*;

use crate::boolean::field::E;

/// Bottom's bit claim: the sum over rows i, words j and bits l of eq(row, i) eq(word, j) eq(bit, l) times bit
/// l of data[j][i] is value.
#[derive(Clone, Debug, PartialEq)]
pub struct BitClaim {
    /// The point of the row coordinates.
    pub row: Vec<E>,
    /// The point of the word coordinates.
    pub word: Vec<E>,
    /// The point of the six coordinates of a bit in its word.
    pub bit: Vec<E>,
    /// The claimed value.
    pub value: E,
}
/// Bottom's input, a claim on the nibble level of the trees: the sum over rows i, words j and nibbles t of
/// eq(row, i) eq(word, j) eq(nib, t) times the product of the leaves of the set bits of nibble t of
/// data[j][i] is value.
#[derive(Clone, Debug, PartialEq)]
pub struct NibClaim {
    /// The point of the row coordinates.
    pub row: Vec<E>,
    /// The point of the word coordinates.
    pub word: Vec<E>,
    /// The point of the four coordinates of a nibble in its word.
    pub(crate) nib: Vec<E>,
    /// The claimed value.
    pub value: E,
}
/// A claim on one level of a batch of product trees, one tree a row: the extension of the level at (row, pos)
/// is value. Dense takes one on the roots and gives one on the leaves.
#[derive(Clone, Debug, PartialEq)]
pub struct LevelClaim {
    /// The point of the row coordinates, which name a tree.
    pub row: Vec<E>,
    /// The point of the coordinates of a node in its level.
    pub pos: Vec<E>,
    /// The claimed value.
    pub value: E,
}
/// Bottom's table claim: the sum over x of eq(tau, x) eq(r, x) times the product over b < 4 of (1 + rs_b lf(4
/// x + b)) is value, where lf gives the leaves and x runs over the nibble's four coordinates and then the
/// word's.
#[derive(Clone, Debug, PartialEq)]
pub struct TableClaim {
    /// The four challenges that weigh the leaves of a nibble.
    pub rs: Vec<E>,
    /// The point of the claim on the nibble level, over the nibble's and the word's coordinates.
    pub tau: Vec<E>,
    /// The point that Bottom's rounds drew, over the same coordinates.
    pub r: Vec<E>,
    /// The claimed value.
    pub value: E,
}
/// The map entry of an absent word, whose bits read as zero.
pub const ABSENT: u32 = u32::MAX;

/// A bit matrix seen through a word map: virtual word v is physical word map[v], or zero where map[v] is
/// ABSENT. Physical word j of row i is data[j * stride + i]. Claims index the virtual words.
#[derive(Copy, Clone)]
pub struct Bits<'a> {
    /// The physical words, a column of stride words for each.
    pub data: &'a [u64],
    /// The distance between the columns of two physical words, at least the number of rows.
    pub stride: usize,
    /// log2 of the number of rows.
    pub log_rows: usize,
    /// log2 of the number of virtual words.
    pub log_words: usize,
    /// For each virtual word, its physical word, the flag SECOND with a word of the second matrix, or ABSENT.
    pub map: &'a [u32],
    /// The second matrix (data, stride), for map entries that carry SECOND.
    pub second: (&'a [u64], usize),
}
/// The flag of a map entry that names a word of the second matrix.
pub const SECOND: u32 = 1 << 30;
/// No second matrix.
pub const NO_SECOND: (&[u64], usize) = (&[], 0);
impl<'a> Bits<'a> {
    /// The rows of virtual word v, or None if it is absent.
    #[inline(always)]
    pub fn word(&self, v: usize) -> Option<&'a [u64]> {
        let j = self.map[v];
        if j == ABSENT {
            return None;
        }
        let (d, s) = if j & SECOND != 0 { self.second } else { (self.data, self.stride) };
        let o = (j & !SECOND) as usize * s;
        Some(&d[o..o + (1 << self.log_rows)])
    }
}
/// The value of a bit claim at (row, word, bit), summed over every bit of the matrix, for the case where
/// a weight that the link would divide by is zero.
#[cfg(feature = "wide")]
pub(crate) fn eval_bit_claim(b: &Bits, row: &[E], word: &[E], bit: &[E]) -> E {
    use crate::boolean::field::eq_table;
    use rayon::prelude::*;
    let (er, ew, eb) = (eq_table(row), eq_table(word), eq_table(bit));
    let rows = 1 << b.log_rows;
    let t: Vec<[E; 256]> = (0..8)
        .map(|k| {
            let mut t = [E::ZERO; 256];
            for v in 1..256usize {
                t[v] = t[v & (v - 1)] + eb[8 * k + v.trailing_zeros() as usize];
            }
            t
        })
        .collect();
    (0..1usize << b.log_words)
        .into_par_iter()
        .map(|j| {
            let Some(col) = b.word(j) else { return E::ZERO };
            let mut acc = crate::boolean::field::EAcc::default();
            for i in 0..rows {
                let w = col[i];
                let mut s = E::ZERO;
                for k in 0..8 {
                    s += t[k][((w >> (8 * k)) & 255) as usize];
                }
                acc.add_prod(s, er[i]);
            }
            acc.reduce() * ew[j]
        })
        .reduce(|| E::ZERO, |a, b| a + b)
}
