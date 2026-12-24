//! Rime: a T-of-N threshold signer for small groups whose signatures pass an unmodified ML-DSA verifier. The key is a
//! sum of short pieces, one for each set of T - 1 parties, held by all parties outside the set; each signer rejects on
//! its own share, and masks hide single responses.
//!
//! Each step takes its state by value, so one process cannot use a state twice (src/single_use.md holds the tests).
#![forbid(unsafe_code)]

mod accept;
mod arith;
mod audit;
mod batch;
mod clear;
mod clear_judge;
mod clear_link;
mod confirm;
mod content;
mod coordinator;
mod describe;
mod dispute;
mod estimate;
mod ext;
mod fips;
mod frame;
mod gate;
mod group;
mod halves;
mod hash;
mod host;
mod judge;
mod keycheck;
mod keygen;
mod link;
mod narrow;
mod once;
mod open;
mod open_link;
mod pack;
mod pair;
mod params;
pub mod parts;
mod piece;
mod repair;
mod rule;
mod sample;
mod session;
mod sets;
pub mod shaped;
mod share;
mod spread;
#[cfg(all(test, target_os = "linux"))]
#[path = "stack/tests.rs"]
mod stack;
mod steer;
mod stuck;
#[cfg(test)]
mod tests;
mod transcript;
mod wanted;
mod wipe;

pub use batch::Batch;
pub use batch::Listed;
pub use batch::Ready;
pub use batch::Signing;
pub use batch::Unsigned;
pub use clear::ClearCommitted;
pub use clear::ClearOffer;
pub use clear::ClearRecord;
pub use clear::ClearRevealed;
pub use clear_link::Attested;
pub use clear_link::ClearCoordinator;
pub use clear_link::ClearPair;
pub use clear_link::ClearRequest;
pub use clear_link::ClearSigner;
pub use clear_link::Judged;
pub use confirm::check_confirmed;
pub use confirm::confirm;
pub use coordinator::Session;
pub use describe::Options;
pub use describe::describe;
pub use describe::describe_with;
pub use describe::description_id;
pub use describe::identity_key;
pub use dispute::ClearAttested;
pub use dispute::Verdict;
pub use group::Group;
pub use group::group;
pub use halves::ClearGroup;
pub use host::description_row;
pub use host::repair_key_for;
pub use keygen::KeyGen;
pub use keygen::Next;
pub use keygen::Relay;
pub use once::Asked;
pub use once::Bound;
pub use once::Drawn;
pub use once::verify_stamped;
pub use open::OpenCommitted;
pub use open::OpenOffer;
pub use open::OpenRevealed;
pub use open_link::OpenCoordinator;
pub use open_link::OpenPair;
pub use open_link::OpenRequest;
pub use open_link::OpenSigner;
pub use params::Form;
pub use params::Row;
pub use params::Suite;
pub use repair::repair_key;
pub use session::Committed;
pub use session::Flagged;
pub use session::Offer;
pub use session::Pending;
pub use session::Revealed;
pub use session::Signer;
pub use stuck::unless_stuck;
pub use wanted::Picks;

/// A party, from 1 to N.
pub type Party = u16;
/// A set of parties, in which bit i - 1 stands for party i.
pub type Parties = u16;
/// An output of 64 bytes of the hash.
pub type Digest = [u8; 64];
/// A seed or key of 32 bytes.
pub type Key = [u8; 32];

/// Why a step refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Abort {
    /// Bytes do not decode or fit. Some signer calls give it for a set that is no quorum, or if T is not 2.
    Malformed,
    /// This party's own digest or entry came back changed, a KeyGen reply has a wrong length, or a Sign request
    /// outside bound sessions holds a seed or signature that fails, which the coordinator tests before it relays it.
    Coordinator,
    /// A value of party j fails a test. In key generation the value bears the signature of j (V4). Else only the
    /// coordinators of sessions give it, for bytes from the link of j. From OpenCoordinator and ClearCoordinator it
    /// convicts j, on links that authenticate each reply. From Session and Batch it holds as far as the link also ties
    /// the reply to its request, and they give it only if no value is empty.
    Party(Party),
    /// A failed test names nobody, as for a draw, a gate, a tag or bytes with no valid signature, a signer is silent,
    /// which an empty value stands for, or a coordinator or ClearSigner has no challenge.
    Nobody,
    /// A call or the frame of a reply does not fit the state or key, or no attempt of a Masked, Flags or Open signer
    /// has a challenge.
    Refused,
    /// The party's share fails the key check (V9). At the end of key generation this happens to honest parties with a
    /// small chance, and they run again.
    KeyCheck,
}

#[cfg(doctest)]
#[doc = include_str!("single_use.md")]
struct SingleUse;
