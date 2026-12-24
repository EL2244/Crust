//! A chain of many epochs on lists of ML-DSA-65 votes, with changes of committee.
//!
//! A term is a run of epochs under one committee. Each member holds one vote key for each term. It
//! posts the next key ahead, and erases the old one when the term ends. All parties pass from one
//! term to the next on attestations by a quorum of the old committee. Simplex, marshal and the
//! broadcast of blocks are Commonware's published crates.

mod application;
pub mod block;
mod body;
pub mod directory;
pub mod elector;
mod ext;
pub mod form;
mod gather;
pub mod mailbox;
pub mod node;
pub mod observer;
mod pool;
pub mod rules;
mod search;
mod slots;
pub mod store;
#[cfg(test)]
#[path = "../tests/twin/mod.rs"]
mod twin;
mod walk;
pub mod wire;

pub use block::Block;
pub use form::{Form, Lists};
pub use mailbox::Mailbox;
pub use node::{Channels, Config, max_payload_size, start};
pub use rules::{Change, Members, Params};
