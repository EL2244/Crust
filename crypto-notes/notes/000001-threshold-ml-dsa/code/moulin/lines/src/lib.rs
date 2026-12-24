//! A nonce for Moulin that spends fewer secret signs. The signs sit on the points of a finite space, and each entry of
//! a block multiplies two signed sums along one line, so one sign serves many entries. A Paley matrix then mixes all
//! entries of the block. The crate holds the linear maps, which each party applies to its own shares, and a batch of
//! Majority Moulin that makes its nonces by them.
#![forbid(unsafe_code)]
// The translation to Lean reads index loops and plain branches, and has no model of what these lints suggest.
#![allow(clippy::manual_div_ceil, clippy::manual_is_multiple_of)]

pub mod batch;
#[cfg(any(test, feature = "testing"))]
pub mod clear;
pub mod coordinator;
pub mod four;
pub mod hash;
pub mod host;
pub mod layout;
pub mod packed;
pub mod paley;
pub mod profile;
pub mod sealed;
pub mod signs;
pub mod suite;
pub mod sums;
pub mod transform;
