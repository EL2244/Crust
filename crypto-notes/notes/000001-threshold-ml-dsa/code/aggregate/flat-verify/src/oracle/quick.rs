//! The calls from saved states, with eight states at once for rows, nodes and streams.
use crate::hash;
use crate::matrix;
#[cfg(not(feature = "gf192"))]
use crate::mldsa::KEY_BYTES;
use alloc::vec::Vec;

#[cfg(not(feature = "gf128"))]
mod keyed;
#[cfg(not(feature = "gf128"))]
pub use keyed::*;

/// The name of a list, from tr of each key.
pub fn list_name(trs: &[u64]) -> [u64; 8] {
    aggregate_hash::list_name(&aggregate_hash::One, trs)
}
/// kd, the digest of a list of keys in its order, under the list's name.
#[cfg(not(feature = "gf192"))]
pub fn key_digest(name: &[u64; 8], list: &[[u8; KEY_BYTES]]) -> [u64; 8] {
    aggregate_hash::key_digest(&aggregate_hash::One, name, list)
}
/// The words of an address's stream that its matrix reads.
pub fn pair_stream(address: u64) -> Vec<u64> {
    let [words, ..] = hash::matrix_streams([address; 8], matrix::WORDS);
    words
}
