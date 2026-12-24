//! The hash calls of the aggregates that no circuit evaluates: SHA-512 in one framing, for the outer and flat
//! proofs, identifiers, salts and the streams that keys expand to.
//!
//! - [`frame`] fixes the bytes of each call.
//! - [`calls`] runs the calls: rows and nodes of trees, digests, blocks of streams, rounds and trials of a
//!   nonce.
//! - [`sha512`] holds the compression function, on plain words and on vector types.
//! - [`keccak`] holds Keccak-f in the same two ways, for the expansion of keys.
#![no_std]
#![forbid(unsafe_code)]
#![allow(clippy::manual_is_multiple_of, reason = "this form translates to Lean")]
extern crate alloc;
pub mod calls;
pub mod frame;
pub mod keccak;
pub mod sha512;

pub use calls::Chain;
pub use calls::Trial;
pub use calls::any_id;
pub use calls::any_salt;
pub use calls::flat_id;
pub use calls::key_digest;
pub use calls::keyed_start;
pub use calls::list_id;
pub use calls::list_name;
pub use calls::list_salt;
pub use calls::statement_key;
pub use calls::stream_block;
pub use calls::tree_call_from;
pub use frame::Class;
pub use frame::Hash;
pub use frame::Strings;
pub use frame::Tree;
pub use keccak::Lanes;
pub use keccak::One;
pub use keccak::States;
pub use sha512::Blocks;
pub use sha512::Lone;
pub use sha512::Words;
