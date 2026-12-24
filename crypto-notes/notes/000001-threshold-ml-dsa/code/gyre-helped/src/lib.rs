//! Helped Gyre: threshold ML-DSA-65 in which an honest-majority committee of helpers prepares attempts on
//! packed shares before the message, and any T signers then sign in three rounds, with f = T - 1 corrupt. A forger
//! against it is a forger against stock ML-DSA-65 (with MLWE for the short masks).
#![no_std]
#![forbid(unsafe_code)]
// A remainder is written with %, the form that translates to Lean.
#![allow(clippy::manual_is_multiple_of)]

extern crate alloc;

pub mod check;
pub mod circuit;
pub mod deal;
pub mod engine;
pub mod ext;
pub mod extension;
pub mod field;
pub mod finish;
pub mod hand_off;
pub mod hash;
pub mod image;
pub mod key;
pub mod keycircuit;
pub mod keygen;
pub mod levels;
pub mod links;
pub mod pack;
pub mod prepare;
pub mod public_test;
pub mod shows;
pub mod sign;
pub mod store;
pub mod wire;

#[cfg(test)]
mod circuit_tests;

/// The depth of stack that ct::wiped! overwrites when a call of a batch, a hand-off or signing ends.
pub(crate) const STACK: usize = 64 * 1024;
/// The same for key generation, in which only Public::new goes deeper, on public data alone.
pub(crate) const KEYGEN_STACK: usize = 256 * 1024;
