//! Simplex on lists of ML-DSA-65 votes with a post-quantum seed for each view.
//!
//! A committee prepares a public table one epoch ahead. Each vote carries a short key that the
//! table tests, and each certificate opens the seed of its view, which names the next leader.

mod actor;
pub mod board;
mod codec;
mod coding;
mod desk;
pub mod elector;
pub mod fields;
mod form;
mod hash;
mod journal;
mod layout;
#[cfg(all(test, feature = "mocks", target_os = "linux"))]
#[path = "../../../code/common/ct/tests/support/left.rs"]
mod leftovers;
#[cfg(feature = "mocks")]
pub mod mocks;
mod parts;
pub mod posts;
pub mod service;
pub mod streams;
mod votes;

pub use elector::FromTable;
pub use fields::{Fields, Opened, Prepared};
pub use layout::Announced;
pub use service::{Config, LISTING, Service, start};
pub use streams::max_size;

/// Lists of votes with the fields of Varve. A field has room for the keys of `H` helpers,
/// so committees may have up to 3H members.
pub type WithSeed<M, const H: usize> =
    chain_seeded::Pair<M, Fields<<M as commonware_cryptography::certificate::Verifier>::PublicKey, H>>;
