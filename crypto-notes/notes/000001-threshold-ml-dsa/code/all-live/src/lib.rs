//! A signer for the case that all N parties answer. The key is a sum of N short pieces, of which any N - T + 1 hide
//! it. Each party rejects on its own piece by a table that matches moments, and pairwise masks show only the sum of
//! the honest responses. The output is a stock ML-DSA-65 signature. A dealer makes the key.
#![forbid(unsafe_code)]

mod accept;
mod coordinator;
mod dealer;
mod ext;
mod group;
mod hash;
mod link;
mod pack;
mod padded;
mod params;
mod party;
mod piece;
mod steer;
mod tables;
mod wipe;

pub use dealer::enrol;
pub use group::Group;
pub use link::Flagged;
pub use link::HEAD;
pub use link::REPLY;
pub use link::Session;
pub use link::Signer;
pub use link::deal;
pub use params::Pieces;
pub use params::Row;
pub use party::Committed;
pub use party::Revealed;

/// Steering and the ends of the local test, for crates that build on this one.
pub mod parts {
    pub use crate::accept::PAD_DRAW;
    pub use crate::accept::accept;
    pub use crate::accept::pad;
    pub use crate::steer::Pick;
    pub use crate::steer::Table;
    pub use crate::steer::admissible;
    pub use crate::steer::offset;
    pub use crate::steer::steer;
    pub use crate::steer::table;
}

/// A party, from 1 to N.
pub type Party = u16;
/// An output of 64 bytes of the hash.
pub type Digest = [u8; 64];
/// A key of 32 bytes.
pub type Key = [u8; 32];

/// Why a step refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Abort {
    /// Bytes do not decode, or have the wrong length.
    Malformed,
    /// A value that came through a carrier does not fit: this party's parcel, the record, its digest, or a seed, which
    /// the coordinator tests before it relays. The carrier may have changed it, the dealer may have formed it so, or it
    /// belongs to another call.
    Coordinator,
    /// A value of party j fails a test: its key at the dealer, or its reply under the right head at the coordinator,
    /// on links that deliver what was sent.
    Party(Party),
    /// A test failed that identifies nobody: a failed draw, a repeated key, a parcel that does not open, or a reply
    /// under another head.
    Nobody,
    /// The call does not fit: a state of another signer or step, a party number outside the group, a context over 255
    /// bytes, another group or session, or an attempt that this party did not accept.
    Refused,
}
