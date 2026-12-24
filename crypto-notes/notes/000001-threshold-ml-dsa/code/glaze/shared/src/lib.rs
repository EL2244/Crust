//! Pingo, Glaze with a check on shares: any T = 2f + 1 of N parties sign under one ML-DSA-65 key that a stock
//! verifier accepts, with at most f corrupt. Signers keep Glaze's nonces and joint test, and check one another's scores on
//! shares that come from seeds.
#![forbid(unsafe_code)]

pub mod coordinator;
pub mod engine;
#[cfg(feature = "parts")]
pub mod ext;
#[cfg(not(feature = "parts"))]
mod ext;
pub mod key;
pub mod keygen;
#[cfg(feature = "lab")]
pub mod lab;
pub mod params;
pub mod session;

// The parts of a step work on secrets with no wipe of their own, so they are public only for tests and for crates that build on this one.
#[cfg(feature = "parts")]
pub mod coin;
#[cfg(not(feature = "parts"))]
mod coin;
#[cfg(feature = "parts")]
pub mod field;
#[cfg(not(feature = "parts"))]
mod field;
#[cfg(feature = "parts")]
pub mod hash;
#[cfg(not(feature = "parts"))]
mod hash;
#[cfg(feature = "parts")]
pub mod latent;
#[cfg(not(feature = "parts"))]
mod latent;
#[cfg(feature = "parts")]
pub mod memory;
#[cfg(not(feature = "parts"))]
mod memory;
#[cfg(feature = "parts")]
pub mod names;
#[cfg(not(feature = "parts"))]
mod names;
#[cfg(feature = "parts")]
pub mod nonce;
#[cfg(not(feature = "parts"))]
mod nonce;
#[cfg(feature = "parts")]
pub mod ramp;
#[cfg(not(feature = "parts"))]
mod ramp;
#[cfg(feature = "parts")]
pub mod relation;
#[cfg(not(feature = "parts"))]
mod relation;
#[cfg(feature = "parts")]
pub mod round;
#[cfg(not(feature = "parts"))]
mod round;
#[cfg(feature = "parts")]
pub mod score;
#[cfg(not(feature = "parts"))]
mod score;
#[cfg(feature = "parts")]
pub mod seeds;
#[cfg(not(feature = "parts"))]
mod seeds;
#[cfg(feature = "parts")]
pub mod shape;
#[cfg(not(feature = "parts"))]
mod shape;
#[cfg(feature = "parts")]
pub mod squares;
#[cfg(not(feature = "parts"))]
mod squares;
#[cfg(feature = "parts")]
pub mod steer;
#[cfg(not(feature = "parts"))]
mod steer;
#[cfg(feature = "parts")]
pub mod stream;
#[cfg(not(feature = "parts"))]
mod stream;
#[cfg(feature = "parts")]
pub mod tree;
#[cfg(not(feature = "parts"))]
mod tree;
#[cfg(feature = "parts")]
pub mod wide;
#[cfg(not(feature = "parts"))]
mod wide;
#[cfg(feature = "parts")]
pub mod wire;
#[cfg(not(feature = "parts"))]
mod wire;

pub use key::bound;

/// Bytes of stack that a call on secrets overwrites when it ends, as a best effort.
const STACK: usize = 1 << 18;

/// Why a step refuses. No refusal is evidence against a party, since the coordinator relays all messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// Bytes do not decode, or have the wrong length.
    Malformed,
    /// The request does not fit the state, the row or the caller's approval.
    Refused,
    /// A test on values of other parties failed, or the tag of the party's own stored string does not hold.
    Test,
    /// This party cannot go on: its own draw, test, search or signature failed, or memory was refused.
    Own,
}
