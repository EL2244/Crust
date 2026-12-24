//! Majority Moulin: any T of N parties sign under one stock ML-DSA-65 key, with the coordinator and at most f =
//! floor((T - 1)/2) parties corrupt. Any f + 1 parties can recover the key unseen, even with an honest
//! coordinator. An honest coordinator identifies cheaters that spoil a batch or a signing session, for its
//! own use alone.
//!
//! The library follows specs/moulin-majority.md without its sealed layer, and README.md lists the differences. A
//! [signer::Signer] and a [signer::Session] are state machines over bytes: the caller carries the bytes,
//! keeps the disk and supplies the random bytes.
//!
//! Start reading at the module [signer], which has a type for each step.
#![forbid(unsafe_code)]
// The code keeps the forms that these lints flag, such as index loops, nested ifs, match in place of matches!
// and div_ceil written out, because it translates to Lean and the proofs rest on these forms.
#![allow(
    clippy::needless_range_loop,
    clippy::manual_div_ceil,
    clippy::match_like_matches_macro,
    clippy::collapsible_if,
    clippy::nonminimal_bool,
    clippy::too_many_arguments,
    clippy::type_complexity,
    clippy::manual_find,
    clippy::manual_map,
    clippy::manual_slice_fill,
    clippy::manual_range_contains,
    clippy::manual_unwrap_or_default,
    clippy::manual_checked_ops,
    clippy::manual_is_multiple_of,
    clippy::while_let_on_iterator,
    clippy::vec_init_then_push,
    clippy::mem_replace_with_default,
    clippy::let_and_return,
    clippy::manual_clear
)]

#[cfg(test)]
extern crate self as moulin_majority_full;

#[macro_use]
mod macros;

#[cfg(not(panic = "unwind"))]
compile_error!(
    "a panic wipes secret values and clears the stack only as it unwinds, so the build must unwind"
);

mod audit;
mod batch;
mod circuit;
mod coordinator;
mod dealt;
mod dist;
mod engine;
mod error;
mod field;
mod fips;
mod guard;
mod hadamard;
mod hash;
mod identify;
mod key;
mod key_share;
mod lift;
mod link;
mod moved;
mod ntt;
mod open;
mod packed;
mod params;
mod participant;
mod pick;
mod plan;
mod prep;
mod program;
mod quorum;
mod replay;
mod resharing;
mod ring;
mod rounds;
mod secret;
mod shamir;
pub mod signer;
mod signing;
mod statistic;
mod task;
#[cfg(test)]
mod tests;
mod wire;

pub use error::{Error, Refusal};
pub use identify::{Column, Misfit, Party, Verdict};
pub use link::Reply;
pub use participant::{Disk, Filled};
pub use plan::{Finding, Pick, Plan};
pub use secret::Secret;
// The coordinator and participant types below are internal. The crate uses them to drive the state machines
// of the module signer and does not export them.
use {
    coordinator::{Coordinator, Turn},
    participant::{Participant, Run, Step},
};

/// The tests of a party or the coordinator. A failure gives `End::Failed`, but see also `End::BadMessage`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Test {
    /// The task has its form and an approval, and fits the committee and the stored share.
    TaskForm,
    /// The party's own entry of each list in a reply stands unchanged.
    OwnEntry,
    /// A reply has the expected lengths, and its values lie in their ranges.
    Encoding,
    /// Each tag for this party in an echo is valid on its own transcript hash.
    EchoTag,
    /// An opened square is a square other than 0, an opened cube is not 0, and a revealed bit is 0 or 1.
    SquareOrBit,
    /// A party's ML-KEM encapsulation key passes the input check of FIPS 203, and it is not blank.
    KemInput,
    /// The disk holds no share for the committee yet.
    FreeName,
    /// The message is approved, and the list of attempts is rising, not empty and unused.
    FreshAttempts,
    /// The listed shares of a coin of the check fit one polynomial of degree f.
    CoinDegree,
    /// A coin of the check avoids the values that the check forbids, such as 1 to M2 in the second fold.
    CoinRange,
    /// The opened scalars of the check satisfy x y = z.
    Products,
    /// The shares of s1 modulo q match those modulo P.
    SharesModQ,
    /// The opened key passes the key test, and every coefficient of t tilde is below 2^20 q.
    KeySize,
    /// The listed shares of the dealt values fit one polynomial of the stated degree.
    DealtDegree,
    /// The shares of an opened value fit one polynomial of the stated degree.
    OpenedDegree,
    /// In a resharing, the combinations of old and new shares differ by the public corrections.
    ResharedRows,
    /// The audit of the rounding pairs passes: each disclosed seed matches its hash, the shares of the audit
    /// sums fit, and the sum of the residues on each row stays within the bound. No party makes this test.
    AuditedRounding,
    /// The run is a batch between its run identifier and its commit point, so it may take the coordinator's End.
    EndAllowed,
    /// A stream has not run out of values.
    StreamLeft,
}

/// Why a run ended early or an input was refused. In an ended run a party at most complains or discloses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// A test failed.
    Failed(Test),
    /// Key generation had fewer than two good mask candidates.
    FewCandidates,
    /// The disk did not take the stored share.
    Disk,
    /// The random source failed, or a guard found a fault, so the process sends nothing more.
    Source,
    /// The coordinator received a malformed message, a complaint, or a false entry in round 2 of OpenLong.
    BadMessage,
    /// The caller named a run that is not live, or one that waits for no such input.
    NoRun,
    /// A batch received the coordinator's End, and its disclosure goes out as its last message.
    Disclosed,
}

/// The verdict of a test, which is its second argument. The name of the test is not read.
fn holds(test: Test, holds: bool) -> bool {
    let _ = test;
    holds
}

/// Ends the run with `End::Failed` if a test fails.
fn check(test: Test, passes: bool) -> Result<(), End> {
    if holds(test, passes) { Ok(()) } else { Err(End::Failed(test)) }
}
