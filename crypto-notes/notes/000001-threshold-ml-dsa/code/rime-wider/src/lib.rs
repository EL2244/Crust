//! Two wider forms of Rime, T-of-N threshold signers whose signatures pass an unmodified ML-DSA-65 verifier. On a
//! ramp, for an honest majority among the signers, the key is a sum of short pieces on a fine grid, one for each set
//! of N - T + 1 holders; each signer subtracts from its share a public combination of estimates that it shares with
//! other parties, runs a table that matches moments on what is left, and pairwise masks show only the sum of the
//! responses. With group estimates, for a few signers among many with T - 1 corrupt, the pieces are integers,
//! each is replaced by its posterior residual given the party's own groups' estimates, and Rime's own test
//! runs on the rest.
#![forbid(unsafe_code)]

mod accept;
/// Bytes of stack that a public call on secrets overwrites when it ends, as a best effort.
pub(crate) const STACK: usize = 1 << 18;
/// The same for the calls that make or load a key, whose frames hold whole groups.
pub(crate) const DEEP: usize = 1 << 20;

/// Keys with every group of each size, dealt in one place, for sizes where a party holds too many pieces to keep.
pub mod big;
mod coordinator;
mod dealer;
mod ext;
mod family;
mod group;
mod hash;
mod keycheck;
mod keygen;
mod labels;
mod lists;
mod named;
mod own;
mod pack;
mod padded;
mod params;
/// Shares, rests and keys for crates that run a test of their own on the rests.
pub mod parts;
mod party;
mod piece;
mod posterior;
mod sets;
mod share;
mod steer;
mod tables;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_mechanisms;
mod wide;
mod wipe;

pub use dealer::deal;
pub use group::Group;
pub use keygen::KeyGen;
pub use keygen::Next;
pub use keygen::Relay;
pub use keygen::check_record;
pub use keygen::describe;
pub use keygen::enrol;
pub use named::Committed;
pub use named::Flagged;
pub use named::HEAD;
pub use named::Heard;
pub use named::LONG_HEAD;
pub use named::Name;
pub use named::Revealed;
pub use named::Session;
pub use named::bound;
pub use params::Cover;
pub use params::Row;
pub use party::Signer;

/// A party, from 1 to N.
pub type Party = u16;
/// A set of parties, in which bit i - 1 stands for party i.
pub type Parties = u64;
/// An output of 64 bytes of the hash.
pub type Digest = [u8; 64];
/// A key of 32 bytes.
pub type Key = [u8; 32];

/// Why a step refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Abort {
    /// Bytes do not decode, or have the wrong length.
    Malformed,
    /// A value that came through a carrier does not fit: this party's own message or parcel, the record under the seal
    /// of the parcel, or a seed, which the coordinator tests before it relays. The carrier may have changed it, the
    /// dealer may have formed it so, or it belongs to another deal.
    Coordinator,
    /// A value of party j fails a test: its enrolment, an entry of key generation under its signature, or, at the
    /// coordinator and on links that deliver what was sent, its reply under the head of the step.
    Party(Party),
    /// A test failed that names nobody: a failed draw, a parcel that does not open, digests of common seeds that differ,
    /// a repeated key, a party that sent nothing, or an entry of key generation that can be a late one.
    Nobody,
    /// A share fails the key check. This happens by design in a small share of honest runs of key generation, and the
    /// parties then run again with fresh bytes.
    Check,
    /// The request does not fit the state.
    Refused,
}
