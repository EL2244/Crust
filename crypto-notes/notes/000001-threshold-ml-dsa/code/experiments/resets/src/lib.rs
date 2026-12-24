//! Repeated sources and copied processes, played against the cores of this workspace through their public calls.
//!
//! A core takes its randomness as an argument and draws nothing else. So a second run on the same seeds and the same
//! requests is a copy of a process, and a second run on the same seeds and other requests is a source that repeats.
//!
//! The public calls of moulin-unaided take its types, but not the two calls that trust their indices.
//!
//! ```
//! fn size(committee: &moulin_unaided::Committee, share: &moulin_unaided::Share) -> usize {
//!     committee.size() + share.committee().size()
//! }
//! ```
//!
//! ```compile_fail,E0624
//! fn key(committee: &moulin_unaided::Committee) -> &[u8] {
//!     committee.key(1)
//! }
//! ```
//!
//! ```compile_fail,E0624
//! fn keys(share: &moulin_unaided::Share) -> usize {
//!     share.keys_for(&[1], 1).len()
//! }
//! ```
#![forbid(unsafe_code)]

pub mod algebra;
pub mod nilas_sessions;
pub mod rime_keys;
pub mod rime_sessions;

use mldsa::Xof;

/// The message that no party approves.
pub const NEVER: &[u8] = b"never approved";

/// A public key with a signature on [NEVER] that the attacker made alone.
pub struct Forgery {
    /// The group's key.
    pub pk: Vec<u8>,
    /// The signature.
    pub sig: Vec<u8>,
}

/// The bytes that a party's source gives at a numbered draw.
pub fn source<const N: usize>(purpose: &str, party: usize, draw: u64) -> [u8; N] {
    let mut out = [0; N];
    let input = format!("resets/{purpose}/{party}/{draw}");
    Xof::shake256().with(input.as_bytes()).finish().squeeze(&mut out);
    out
}
