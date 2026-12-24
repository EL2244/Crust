//! Rime with earned responses: a fixed set, or any T of N parties, signs for an unmodified ML-DSA-65 or ML-DSA-87
//! verifier, with T - 1 of them corrupt and no helper. A process keeps a credit in memory, which attempts raise and
//! responses spend, and no count on disk.
//!
//! Each step takes its state by value, so one process cannot use a state twice (src/single_use.md holds the tests).
#![forbid(unsafe_code)]
// A remainder is written with %, the form that translates to Lean.
#![allow(clippy::manual_is_multiple_of)]
// A step that stays gives its state back by value, and nested tests translate to Lean where chains do not.
#![allow(clippy::result_large_err, clippy::collapsible_if)]

/// The functions that the specification takes unchanged from Rime under two counts, and calls into other crates.
mod capped {
    pub(crate) mod cholesky;
    pub(crate) mod ext;
    pub(crate) mod fixed;
    pub(crate) mod hash;
    pub(crate) mod round;
    pub(crate) mod spectrum;
    pub(crate) mod wipe;
}
use capped::cholesky;
#[cfg(not(feature = "trial-rows"))]
use capped::ext;
use capped::fixed;
use capped::hash;
use capped::round;
use capped::spectrum;
use capped::wipe;
#[cfg(feature = "trial-rows")]
use hooks::ext;

mod admit;
mod coordinator;
mod file;
pub mod fixed_set;
mod frame;
mod group;
pub mod groups;
#[cfg(feature = "trial-rows")]
pub mod hooks;
mod host;
mod nonce;
mod pack;
mod params;
mod pick;
mod picks;
pub mod pieces;
mod prime;
mod process;
mod respond;
mod rows;
mod samples;
mod session;
mod signer;
mod steer;
mod test;
#[cfg(feature = "trial-rows")]
pub mod units;
#[cfg(feature = "trial-rows")]
pub mod vectors;
mod view;
mod wire;

pub use coordinator::Answer;
pub use coordinator::Coordinator;
pub use coordinator::Session;
pub use file::FILE_BYTES;
pub use file::File;
pub use file::Rate;
pub use group::Group;
pub use host::Host;
pub use host::Limits;
pub use params::Kind;
pub use params::Row;
pub use process::Process;
pub use session::Committed;
pub use session::Flagged;
pub use session::Opened;
pub use session::Refined;
pub use session::Revealed;
pub use session::Stop;
#[cfg(feature = "trial-rows")]
pub use session::plays;
pub use signer::Signer;
pub use wire::file_named;
pub use wire::handle_named;
pub use wire::head;
pub use wire::message_named;
pub use wire::set_named;

/// A party, from 1 to N, or from 0 to N - 1 on small groups.
pub type Party = u16;
/// A set of parties, in which bit 0 stands for the first party.
pub type Parties = u64;
/// An output of 64 bytes of a hash.
pub type Digest = [u8; 64];
/// A seed or key of 32 bytes.
pub type Key = [u8; 32];
/// The name that the transport gives the caller of a request.
pub type Account = [u8; 32];

/// Why a step refuses. Key generation keeps the errors of the crate that each kind comes from, so one fault can give
/// other variants in other kinds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Abort {
    /// Bytes do not decode or have the wrong length, a description or a record fails a test of its form, or an ask is false.
    Malformed,
    /// In a session, a request lacks the own digests at the own place, or holds a seed that fails its digest, which the
    /// coordinator tests before it relays it. The name holds if the transport delivers what the caller sent.
    Coordinator,
    /// Party j sent a value that fails a test: in key generation a key, a coin or an opening that j signed, and at the
    /// coordinator of a session a reply that echoes the request to j, on the link of j. It also names the place of an
    /// invalid key in a description.
    Party(Party),
    /// A test failed that names nobody, such as an empty reply, a false tag, a short mask, a failed draw of a nonce or in a
    /// deal, public data that do not check, or a changed, late or foreign message of key generation at a fit length (the
    /// Relays of a fixed set and of pieces give it at any length). A deal gives it on unfit shares or pair keys and on
    /// any unsigned parcel.
    Nobody,
    /// A reply answers another request, or its sender reached another pick. This names nobody.
    Stale,
    /// The host handed in a wait after Session::again. This names nobody.
    Waited,
    /// In a session, where a group is formed, at a load, at a start, or in a run or a deal, the own seed, store, memory or
    /// build failed a test, or the description has no place for the seed. The host ends all processes of the party and
    /// keeps a mark that only a person clears.
    Fault,
    /// The key check failed. This ends a small share of honest runs, and the parties start again on fresh bytes.
    Check,
    /// The request does not fit the state, the process, the file, the approval or the signer set, a call comes out of
    /// turn, a description, a record or the tallies of a check do not fit the row, the use or each other, or a seed,
    /// fresh bytes or a host key are unfit as inputs.
    Refused,
}

#[cfg(doctest)]
#[doc = include_str!("single_use.md")]
struct SingleUse;
