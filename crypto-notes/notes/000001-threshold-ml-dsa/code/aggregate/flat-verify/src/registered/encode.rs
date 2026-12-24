//! Tree 0 of the registered form: the columns' values at the points, and the leaves that hold them.
//! It follows moraine-flat.md, section 8, under Columns, Points and Tree 0. A block is 64 positions.
//! The points of an aligned range of 2 m positions are the roots of x^(2 m) = s^2.
//! x^m is s in its first half and -s in its second, so a column reduces range by range, as in FIPS 204's NTT.
use super::LOG_COSET;
use super::LOG_PLACES;
use crate::fp;
use crate::fq;

#[cfg(any(test, not(feature = "vector")))]
#[cfg_attr(feature = "vector", allow(dead_code, reason = "tests use a part"))]
mod plain;
#[cfg(not(feature = "vector"))]
pub use plain::{block_level, coset_digests, coset_values, row};
#[cfg(feature = "vector")]
mod quick;
#[cfg(feature = "vector")]
pub use quick::{block_digests, block_level, leaves};

/// The prime q of the key's rows.
const Q: u64 = fq::Q as u64;
/// The prime p of the matrices.
const P: u64 = fp::P;
/// Positions in a block.
pub const BLOCK: usize = 1 << LOG_PLACES;
/// Blocks in a coset.
pub const BLOCKS: usize = 1 << (LOG_COSET - LOG_PLACES);

/// The product a b mod M, for a and b below M.
fn mul<const M: u64>(a: u64, b: u64) -> u64 {
    if M == P { fp::mulp(a, b) } else { a * b % M }
}
/// The power a^e mod M.
fn pow<const M: u64>(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e != 0 {
        if e & 1 == 1 {
            r = mul::<M>(r, a)
        }
        a = mul::<M>(a, a);
        e >>= 1
    }
    r
}
/// The base of the points: 10 mod q and 3 mod p.
const fn base(m: u64) -> u64 {
    if m == Q { 10 } else { 3 }
}
/// brv13 of the low 13 bits of a position.
fn turned(position: u32) -> u64 {
    let mut turn = 0;
    for b in 0..LOG_COSET {
        turn += ((position >> b & 1) as u64) << (LOG_COSET - 1 - b)
    }
    turn
}
/// The point of a position mod M: base^(k + brv13(y) (M - 1) / 8,192) at position 8,192 k + y.
pub fn point<const M: u64>(position: u32) -> u64 {
    let coset = (position >> LOG_COSET) as u64;
    pow::<M>(base(M), coset + turned(position) * ((M - 1) >> LOG_COSET))
}
