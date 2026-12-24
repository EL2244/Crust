//! Pingo with helpers: T_0 of N holders approve a message, for a T_0 above f that the key fixes, and a set of
//! T = 2f + 1 holders takes part in the signature, under one ML-DSA-65 key that a stock verifier accepts. Signers that
//! do not approve are helpers, and take all other steps. In the module ahead they leave before the message, and in
//! the module dealt provers deal their own masks among 25.
#![forbid(unsafe_code)]

/// A vector that is overwritten whole when it is freed.
#[cfg(not(lean))]
macro_rules! emptied {
    ($list:expr) => {
        crate::emptied::Emptied($list)
    };
}

/// The translation to Lean reads the vector alone.
#[cfg(lean)]
macro_rules! emptied {
    ($list:expr) => {
        $list
    };
}

pub mod ahead;
pub mod coordinator;
pub mod dealt;
#[cfg(not(lean))]
mod emptied;
pub mod key;
pub mod keygen;
#[cfg(feature = "lab")]
pub mod lab;
pub mod rows;
pub mod session;

// These parts work on secrets with no wipe of their own, so they are public only for tests.
#[cfg(feature = "dealer")]
pub mod names;
#[cfg(not(feature = "dealer"))]
mod names;
#[cfg(feature = "dealer")]
pub mod nonce;
#[cfg(not(feature = "dealer"))]
mod nonce;
#[cfg(feature = "dealer")]
pub mod pieces;
#[cfg(not(feature = "dealer"))]
mod pieces;

pub use pingo::Abort;
pub use pingo::engine::Layout;

/// Bytes of stack that a call on secrets overwrites when it ends, as a best effort.
const STACK: usize = 1 << 18;
