//! The commitment to one shard of a key list, in a plain form that translates to Lean.
#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
extern crate alloc;

mod code;
mod hash;
mod rows;
#[cfg(test)]
mod tests;
mod tree;

pub use hash::{Digest, Salt, hash};
pub use rows::KEY_BYTES;
pub use tree::commitment;
