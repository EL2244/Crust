//! The matrix of a key: the ring pair `(a, b)` for the digest, drawn from the key's address by exact rejection.
//! It follows moraine-flat.md, section 2, on the matrix, and section 4, on the digest.
use crate::fp;
#[cfg(feature = "vector")]
use crate::hash;
use crate::oracle::pair_stream;
use alloc::vec::Vec;

/// The degree of the digest's ring `F_p[Z]/(Z^4096 + 1)`.
pub const DEGREE: usize = 4096;
/// The count of stream words that a matrix reads: 8,211 draws, 19 more than the 8,192 that it keeps.
pub const WORDS: usize = 5_474;

/// The matrix `(a, b)` of one address, with coefficients in `[0, p)`.
/// The default has no coefficients and stands for a short matrix.
#[derive(Clone, Default)]
pub struct Matrix {
    /// The first 4,096 kept draws.
    pub a: Vec<u64>,
    /// The next 4,096 kept draws.
    pub b: Vec<u64>,
}
/// Appends draw i of a pair of words, bits 41 i to 41 i + 40, if it lies below `p`.
fn keep(kept: &mut Vec<u64>, pair: u128, i: u32) {
    let draw = (pair >> (fp::BITS * i)) as u64 % (1 << fp::BITS);
    if draw < fp::P {
        kept.push(draw)
    }
}
/// The draws below `p` among the three of each two words, the low word first.
fn kept(words: &[u64]) -> Vec<u64> {
    let mut kept = Vec::with_capacity(2 * DEGREE + 19);
    for j in 0..words.len() / 2 {
        let pair = words[2 * j] as u128 + ((words[2 * j + 1] as u128) << 64);
        keep(&mut kept, pair, 0);
        keep(&mut kept, pair, 1);
        keep(&mut kept, pair, 2)
    }
    kept
}
impl Matrix {
    /// Gives the matrix of an address, or None if its stream is short.
    pub fn of(address: u64) -> Option<Self> {
        Self::from_words(&pair_stream(address))
    }
    /// Gives the matrix of each address in turn, or None where its stream is short.
    /// It computes the streams eight addresses at a time.
    #[cfg(feature = "vector")]
    pub fn of_slots(addresses: &[u64]) -> Vec<Option<Self>> {
        let eight = |some: &[u64]| {
            // A last chunk of fewer than eight repeats its last address; the extra streams are dropped.
            let lanes = core::array::from_fn(|i| some[i.min(some.len() - 1)]);
            let streams = hash::matrix_streams(lanes, WORDS).into_iter().take(some.len());
            streams.map(|words| Self::from_words(&words))
        };
        addresses.chunks(8).flat_map(eight).collect()
    }
    /// Tells whether the matrix is short, as the default is.
    /// A list may hold such a key, and Verify with a digest refuses Address when a set index has one.
    pub fn is_short(&self) -> bool {
        self.b.len() != DEGREE
    }
    /// Reads three draws of 41 bits from each two words and takes the first 8,192 that lie below `p`.
    /// It gives None if there are fewer.
    pub fn from_words(words: &[u64]) -> Option<Self> {
        let kept = kept(words);
        if kept.len() < 2 * DEGREE {
            return None;
        }
        Some(Self { a: kept[..DEGREE].to_vec(), b: kept[DEGREE..2 * DEGREE].to_vec() })
    }
}
