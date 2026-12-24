//! The prover's side of the Boolean half and the opening of specs/aggregate-inner-proof.md.
//! The definitions that it shares with the verifier live in `circuits::boolean`, which it re-exports.
//! The inner verifier checks these steps in `circuits::forms::boolean_half`.
//! Some submodules exist only with the feature `wide`.
#![allow(clippy::needless_range_loop)]
pub use circuits::boolean::*;

pub mod partial;

pub mod shape;

pub mod tables;
pub mod tail;

pub mod witness;

pub mod ntt;

pub mod ntt_planes;

pub mod link_sums;

#[cfg(feature = "wide")]
pub mod refold;

#[cfg(feature = "wide")]
pub mod wide;

#[cfg(feature = "wide")]
pub mod queries;

pub mod slot;

#[cfg(feature = "wide")]
pub mod setup;

pub mod linear_check;

pub mod opening;

pub mod transcript;

pub mod commit;

#[cfg(feature = "wide")]
pub mod second_group;

pub mod merkle;

pub mod circuit;

pub mod zerocheck;

pub mod rounds;

pub mod field;

pub mod simd;
#[cfg(test)]
mod tests;
