//! An extractable digest of ML-DSA-65 signatures. It sums up to 4,096 signatures into 82 kB. A security
//! proof can choose the public matrices so that a trapdoor reads one chosen key's signature out of the
//! digest, and Module-LWE hides which key. All data that honest parties handle are public, so the time of a
//! call may depend on its input.
#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
extern crate alloc;

mod digest;
mod digits;
mod ext;
mod matrix;
mod ring;
#[cfg(test)]
mod tests;
mod trapdoor;

pub use digest::{DIGEST_BYTES, Digest, REMAINDER, Sum, is_opening};
pub use digits::{BOUND, Digits, in_range, pack, unpack};
pub use matrix::{KeyMatrix, STREAM_BYTES, Stream, address, matrix_of, plant, stream};
pub use ring::P;
pub use trapdoor::{LAMBDA, MAX_SIGNATURES, Trapdoor};
