//! Freshet: the two votes of a view of consensus give one stock ML-DSA-65 signature on the block.
//!
//! The notarize vote shows a row of a lock that opens a salt, and the finalize vote shows a row of a second lock that
//! opens the shares of the response. [Holding] forms both votes, [notarization] and [finalization] gather them, and
//! [card] is the verifier. [prepare] makes the key, the nonces and the locks of a session. The feature parts opens the
//! modules below the steps, and two readers for a host that tests signatures itself.
#![forbid(unsafe_code)]
// A quotient rounded up is written out, the form that translates to Lean.
#![allow(clippy::manual_div_ceil)]

pub mod card;
#[cfg(feature = "lab")]
pub mod dealer;
#[cfg(feature = "parts")]
pub mod decode;
#[cfg(not(feature = "parts"))]
mod decode;
mod ext;
pub mod finalization;
#[cfg(feature = "parts")]
pub mod holding;
#[cfg(not(feature = "parts"))]
mod holding;
#[cfg(feature = "parts")]
pub mod label;
#[cfg(not(feature = "parts"))]
mod label;
#[cfg(feature = "parts")]
pub mod lock;
#[cfg(not(feature = "parts"))]
mod lock;
#[cfg(feature = "parts")]
pub mod members;
#[cfg(not(feature = "parts"))]
mod members;
pub mod notarization;
pub mod prepare;
#[cfg(feature = "parts")]
pub mod setting;
#[cfg(not(feature = "parts"))]
mod setting;
#[cfg(feature = "parts")]
pub mod steer;
#[cfg(not(feature = "parts"))]
mod steer;
pub mod stored;
#[cfg(feature = "parts")]
pub mod table;
#[cfg(not(feature = "parts"))]
mod table;

pub use card::Carded;
pub use finalization::Shares;
pub use holding::Holding;
pub use members::{Frame, Members, head, retirement};
pub use nilas::{Digest, PK_LEN, SIG_LEN};
pub use notarization::{Claim, Opened, Rows};
pub use setting::Setting;
pub use table::{NONE, Table, Terms};

/// The bytes of the salt that stands before the message.
pub const SALT_LEN: usize = 48;
/// The bytes of a finalization: the salt, then the signature.
pub const FINAL_LEN: usize = SALT_LEN + SIG_LEN;

/// Why a step refused its input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// A wrong length, a value out of range, or a stored holding that fails its check.
    Malformed,
    /// The number of parties lies outside 4 to 128, two keys are equal, hello names no party of the group, or a
    /// stored holding names another party.
    Members,
    /// The table is not the one to which the state belongs.
    Table,
    /// The view lies outside the terms, or has no nonce.
    View,
    /// The numbers of nonces do not rise, leave their block or name no nonce, or a shift is out of range.
    Nonces,
    /// The message does not begin with a view and the note, or is not that of the notarization.
    Message,
    /// The party has voted otherwise in this view, or its vote has been counted.
    Voted,
    /// A signature or shown key fails, signing fails, or a card does not list exactly count > f vouches.
    Signature,
    /// The group is not the session's, the party's own life is not listed, or more than f parties did not join.
    Session,
    /// A set of dealers is too small, out of order, repeats a dealer, leaves the set that must hold it, or
    /// holds a dealer whose points the party lacks, or points fail a test.
    Dealers,
    /// Fewer than T parties echoed the decision.
    Quorum,
    /// An opening does not give its digest, or holds a value of q or more.
    Opening,
    /// No rows fit the columns of 2f + 1 senders.
    Columns,
}
