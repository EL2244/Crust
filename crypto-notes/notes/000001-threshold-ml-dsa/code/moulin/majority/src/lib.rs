//! Majority Moulin: any T of N parties sign under one ML-DSA-65 key, if at most (T - 1)/2 of them are corrupt.
//!
//! Parties and the coordinator are state machines from bytes to bytes. The caller carries the bytes, stores shares and
//! gives seeds.
#![forbid(unsafe_code)]
// The translation to Lean reads plain branches, assignments and values, and has no model of what these lints suggest.
#![allow(
    clippy::collapsible_if,
    clippy::field_reassign_with_default,
    clippy::result_large_err,
    clippy::manual_is_multiple_of,
    clippy::type_complexity,
    clippy::wrong_self_convention,
    clippy::large_enum_variant
)]

#[cfg(test)]
extern crate self as moulin_majority;
#[cfg(test)]
#[path = "../support/run.rs"]
mod run;

pub mod channel;
pub mod coins;
pub mod committee;
pub mod coordinator;
pub mod deal;
pub mod decode;
pub mod engine;
pub mod ext;
pub mod extension;
pub mod fold;
pub mod group;
pub mod host;
mod identify;
pub mod key;
pub mod key_file;
pub mod keygen;
pub mod open;
pub mod packed;
pub mod pairs;
pub mod plain;
pub mod prepare;
pub mod relations;
pub mod reshare;
pub mod rounding;
pub mod sealed;
pub mod select;
pub mod sign;
pub mod suite;
pub mod wire;

/// Why a party ends a session. It then sends nothing more.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// The task or request is not one that the party takes.
    Task,
    /// No reply was due, or handed view tags give no complaint.
    OutOfTurn,
    /// A reply has a false length, or a value out of range.
    Malformed,
    /// A list does not hold what the party sent.
    OwnEntryChanged,
    /// In a batch or an online phase: the tag of the party named here is false. The caller sends this one byte to
    /// the coordinator.
    Complaint(u8),
    /// In key generation or resharing, or in the sealed layer: a tag is false.
    FalseTag,
    /// At the coordinator of key generation or resharing: a message is missing or malformed.
    Missing,
    /// An opened square is 0 or no square, or an opened cube is 0.
    NoSquare,
    /// An opened bit is neither 0 nor 1.
    NoBit,
    /// A coin of the check has a value that would drop a mask, or the coin that weighs the slots is 0.
    BadCoin,
    /// Listed points lie on no polynomial of the due degree, or a listed value misses its hash.
    Inconsistent,
    /// A relation failed its check, or the shares mod P and mod q, or old and new shares, do not agree.
    FalseRelation,
    /// The draw of the audit refused all words that it may read.
    Spent,
    /// The new key failed a test of size, or too few masks were in range. Chance gives this, and a cheater can force it.
    Retry,
}

/// What a party does after a reply.
pub enum Step<T> {
    /// It sends this message, which may be empty, and waits.
    Send(Vec<u8>),
    /// It ends with a result and a last message, which may be empty.
    Done(T, Vec<u8>),
}

/// Ends the session unless the test holds.
pub fn require(holds: bool, abort: Abort) -> Result<(), Abort> {
    if holds { Ok(()) } else { Err(abort) }
}
