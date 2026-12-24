//! The rules that lists of votes add to a chain, as plain functions on bytes.
//!
//! A certificate is a list of stock ML-DSA-65 signatures by a quorum of a committee. This crate
//! fixes what a vote key signs, when a list passes, what counts as evidence of a double vote, what
//! a header holds, and how a light client walks from turn to turn. It does no input or output and
//! holds no secret. Hashes come from `hash` and signature checks from `ext`, on bytes alone.

#![forbid(unsafe_code)]
#![no_std]

extern crate alloc;

pub mod bytes;
pub mod client;
pub mod committee;
pub mod evidence;
pub mod ext;
pub mod hash;
pub mod header;
pub mod label;
pub mod list;
pub mod vote;

/// Bytes of a digest.
pub const DIGEST: usize = 48;
/// Bytes of an ML-DSA-65 public key.
pub const KEY: usize = 1952;
/// Bytes of an ML-DSA-65 signature.
pub const SIGNATURE: usize = 3309;

/// A digest: 48 bytes, so that a collision costs what ML-DSA-65's category asks.
pub type Digest = [u8; DIGEST];

/// The digest that stands for "none", as in a header that names no next committee.
pub const NONE: Digest = [0u8; DIGEST];
