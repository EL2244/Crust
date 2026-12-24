//! The Boolean half of the inner proof and its opening, as in specs/aggregate-inner-proof.md, sections 2, 8
//! and 9. Its submodules hold the slot circuit, the zerocheck, the linear check, the closing rounds and the
//! opening. They also hold the fields, the inner hash, the transcript and the code of
//! specs/aggregate-proof-system.md, sections 1, 2 and 4.
//! The Merkle trees follow section 9 of the inner proof's file.
//! The submodules `setup`, `second_group` and `queries` exist only with the feature `wide`.
#![allow(clippy::needless_range_loop)]
pub mod arr;
pub mod circuit;
pub mod commit;
pub mod field;
pub mod keccak;
pub mod linear_check;
#[cfg(test)]
mod meaning;
pub mod merkle;
pub mod opening;
#[cfg(feature = "wide")]
pub mod queries;
pub mod rounds;
#[cfg(feature = "wide")]
pub mod second_group;
#[cfg(feature = "wide")]
pub mod setup;
pub mod simd;
pub mod slot;
#[cfg(test)]
mod tests;
pub mod transcript;
pub mod wide;
pub mod zerocheck;
