//! Nilas: exactly T of N parties make a short-lived ML-DSA key as a sum of fresh Gaussian shares, vouch for it
//! under their identity keys, and sign in two rounds with no rejection until the key's budget of leakage is spent.
//!
//! [party] and [coordinator] hold the protocol and [certificate] the verifier. The other modules are parts that the
//! related designs share. Each state is consumed by its step, so a share opens once and a nonce answers once.
#![forbid(unsafe_code)]

pub mod blame;
pub mod certificate;
pub mod challenge;
pub mod commit;
pub mod coordinator;
pub mod draw;
pub mod ext;
pub mod hash;
pub mod ledger;
pub mod list;
pub mod params;
pub mod party;
pub mod suite;
pub mod vector;

pub use suite::{PK_LEN, SIG_LEN};

/// A hash value of 64 bytes.
pub type Digest = [u8; 64];
/// The opening of a commitment.
pub type Opening = [u8; 48];
/// The coordinator's fresh contribution to the rotations.
pub type Salt = [u8; 32];
/// Fresh uniform bytes for one draw.
pub type Seed = [u8; 64];

/// Why a step refused its input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// A wrong length, or a value out of range.
    Malformed,
    /// The group or key that the caller passed is not the one to which the state belongs.
    List,
    /// The signer set is not T rising numbers of the list, or lacks the party.
    SignerSet,
    /// Dates out of order or past the end of the list, a note over 255 bytes, or terms that a root refuses.
    Terms,
    /// The terms, context or message in the request are not those that the caller approved.
    Disagreement,
    /// The list of digests lacks the party's own commitment at its place, or the nonce is another signer's.
    OwnCommitment,
    /// An opening does not give its digest.
    Opening,
    /// The identity key is not the listed one, was asked under a context of vouches, or gave no signature.
    Identity,
    /// A vouch, or another signature on a key, does not verify.
    Vouch,
    /// The key has served its last session, or the challenge does not fit the budget.
    Budget,
    /// A response fails the public test.
    Response,
}
