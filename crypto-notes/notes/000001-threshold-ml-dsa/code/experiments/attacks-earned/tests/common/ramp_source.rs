// The source of rime-wider, built again inside a file of tests, which takes this text by include!. So cheaters and judges
// reach inner calls, while honest parties run the same code as in the crate. The lines below repeat its lib.rs.
#[allow(dead_code, unused_imports)]
#[path = "../../../../rime-wider/src"]
mod source {
    pub mod accept;
    pub mod big;
    pub mod coordinator;
    pub mod dealer;
    pub mod ext;
    pub mod family;
    pub mod group;
    pub mod hash;
    pub mod keycheck;
    pub mod keygen;
    pub mod labels;
    pub mod lists;
    pub mod named;
    pub mod own;
    pub mod pack;
    pub mod padded;
    pub mod params;
    pub mod parts;
    pub mod party;
    pub mod piece;
    pub mod posterior;
    pub mod sets;
    pub mod share;
    pub mod steer;
    pub mod tables;
    pub mod wide;
    pub mod wipe;
}
#[allow(unused_imports)]
use source::*;
#[allow(unused_imports)]
use {
    dealer::deal,
    group::Group,
    keygen::KeyGen,
    keygen::Next,
    keygen::Relay,
    keygen::check_record,
    keygen::describe,
    keygen::enrol,
    named::Committed,
    named::Flagged,
    named::HEAD,
    named::Heard,
    named::LONG_HEAD,
    named::Name,
    named::Revealed,
    named::Session,
    named::bound,
    params::Cover,
    params::Row,
    party::Signer,
};

const STACK: usize = 1 << 18;
const DEEP: usize = 1 << 20;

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
    /// A value that came through a carrier does not fit.
    Coordinator,
    /// A value of party j fails a test.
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
