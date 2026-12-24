//! Range keys: N parties, of which under a third may be corrupt, deal a short-lived ML-DSA-65 key together with all
//! of its nonces on Shamir shares, and then sign in three rounds, or in five at most while corrupt parties lie.
//!
//! [keygen] and [signer] hold the steps of a party, [coordinator] those of the untrusted relay, [judge] the test of a
//! complaint for all other readers, [card] the verifier and [root] the approver of a root. Widths, sampler,
//! rounding, steering, ledger and member list are Nilas's.
#![forbid(unsafe_code)]
// A quotient rounded up is written out, the form that translates to Lean.
#![allow(clippy::manual_div_ceil)]

pub mod card;
pub mod coordinator;
pub mod deal;
pub mod decode;
pub mod echo;
mod ext;
pub mod hash;
pub mod judge;
pub mod keygen;
pub mod label;
pub mod lot;
pub mod root;
pub mod shape;
pub mod share;
pub mod signer;
#[cfg(test)]
mod tests;
pub mod wire;

pub use keygen::Identity;
pub use nilas::certificate::Terms;
pub use nilas::{Digest, PK_LEN, SIG_LEN, Salt, Seed};
pub use shape::{Group, Shape};

/// A secret that a party keeps for good. It enters each draw, so that a weak source of seeds alone shows nothing.
pub type Lasting = [u8; 32];

/// Why a step refused its input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// A wrong length, or a value out of range.
    Malformed,
    /// The list has under four parties, a threshold other than f + 1 or two equal keys, or is not the session's, or
    /// the key of a card begins with another seed than the group's.
    List,
    /// The dates are out of order or pass the end of the list, or the policy or format of a root refuses terms or key.
    Terms,
    /// The party's own life is not listed, or more than f parties did not join.
    Life,
    /// A key, digest or signature of another party's join fails.
    Join,
    /// The identity key is not the listed one, gave no signature, or refuses the context.
    Identity,
    /// A set of dealers is too small, out of order, or holds a dealer whose points the party lacks, or
    /// points fail the degree test.
    Dealers,
    /// Fewer than N - f parties echoed the decision.
    Quorum,
    /// The index is out of range, is not the approved one, has been echoed for another request, or has not been echoed.
    Index,
    /// The sum is not the one that the plan fixed.
    Sum,
    /// An opening does not give its digest.
    Opening,
    /// The challenge does not fit the budget.
    Budget,
    /// A vouch does not verify.
    Vouch,
}
