//! A chain on pairs: three or four parties beside one cheater sign for an unmodified ML-DSA-65 verifier.
//! Each piece of a nonce belongs to a pair of parties, commitments open ahead of the message, a late coin
//! makes the challenges fresh, and a chain stops at the first pass, so that all later commitments
//! serve again.
#![forbid(unsafe_code)]
// A remainder is written with %, the form that translates to Lean.
#![allow(clippy::manual_is_multiple_of)]

#[cfg(test)]
extern crate self as ogive;

mod block;
mod chain;
mod circuit;
mod coordinator;
mod describe;
mod digits;
mod ext;
mod fixed;
mod frame;
mod group;
mod halves;
mod keeper;
mod keycheck;
mod keygen;
#[cfg(test)]
mod lab;
mod link;
mod list;
mod load;
mod making;
mod nonce;
mod pack;
mod params;
mod piece;
mod pool;
mod prove;
mod record;
mod relay;
mod response;
mod round;
mod score;
mod seen;
mod session;
mod sets;
mod signer;
mod stage;
mod switch;
#[cfg(test)]
mod tests;
mod transcript;
mod wipe;
mod wires;

pub use coordinator::Coordinator;
pub use coordinator::Stocking;
pub use describe::describe;
pub use describe::description_id;
pub use describe::identity_key;
pub use group::Group;
pub use keeper::Keeper;
pub use keygen::KeyGen;
pub use keygen::Keying;
pub use keygen::Relay;
pub use list::Asked;
pub use list::read_list;
pub use making::Made;
pub use making::Making;
pub use params::Form;
pub use params::Pieces;
pub use params::Row;
pub use pool::Pool;
pub use record::group;
pub use relay::PoolRelay;
pub use seen::Seen;
pub use session::Next;
pub use session::Plan;
pub use session::Session;
pub use signer::Signer;

/// A party, from 1 to N.
pub type Party = u16;
/// A set of parties, in which bit i - 1 stands for party i.
pub type Parties = u16;
/// An output of 64 bytes of the hash.
pub type Digest = [u8; 64];
/// A seed or key of 32 bytes.
pub type Key = [u8; 32];
/// The name of a pool or of a list in requests: the first 16 bytes of its digest.
pub type Name = [u8; 16];

/// Why a step refuses. Only Party names a party, on its own signature.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Abort {
    /// Bytes do not decode, have a wrong length, or hold a value out of range.
    Malformed,
    /// This party's own value came back changed, a reply in key generation has a wrong length, or a string of a toss
    /// or a seed of a block fails the test that the coordinator runs before it relays them.
    Coordinator,
    /// In key generation, a key of ML-KEM or a coin that party j signed fails its test.
    Party(Party),
    /// A test fails that names nobody: a draw, a MAC, a proof, a coin, a showing, or a value with no valid signature.
    Nobody,
    /// A request does not fit the state, the key or the approval.
    Refused,
    /// A share fails the key check. At the end of key generation this happens to honest parties with a small chance,
    /// and they run again.
    KeyCheck,
}
