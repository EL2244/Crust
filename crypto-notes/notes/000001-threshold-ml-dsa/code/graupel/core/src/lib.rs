//! Graupel: threshold ML-DSA-65 signing by an encrypted seed, for any T of N parties with up to T - 1 corrupt.
//!
//! A table of ciphertexts, made once, encrypts a seed of a pseudorandom generator. For each block of seven attempts,
//! every party evaluates the generator homomorphically on a public coin and gets encryptions of a nonce and of the
//! values that the rejection test needs. The parties hold Shamir shares of the opening key, so each turns the
//! encryptions into shares of the nonce and later of the signature's z. A lock hides each party's share of z unless
//! the attempt passed the rejection test. The signature is a stock ML-DSA-65 signature.
//!
//! Parties and coordinator are state machines from bytes to bytes. party::start takes the fresh bytes of a
//! batch, and each later draw follows from them. The caller carries the messages.
#![forbid(unsafe_code)]
// Division rounded up is written out, the form that translates to Lean.
#![allow(clippy::manual_div_ceil)]

pub mod arith;
pub mod assembled;
pub mod commit;
pub mod coordinator;
pub mod dealer;
pub mod engine;
pub mod ext;
pub mod fips;
pub mod gate;
pub mod hash;
pub mod key;
pub mod lock;
pub mod mark;
pub mod pads;
pub mod party;
pub mod pick;
pub mod sampler;
pub mod session;
pub mod sharing;
pub mod stored;
pub mod table;
pub mod wire;

/// The most parties of a key.
pub const MAX_PARTIES: usize = 128;

/// Why a party or the coordinator stops. A party that stops drops its batch, except for a refused request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// Bytes of the wrong length or outside their ranges.
    Malformed,
    /// A task that names another key, a party outside it, or too few or too many of something.
    BadTask,
    /// The table is not the one that the key names.
    WrongTable,
    /// A list does not show the party's own entry at its place.
    OwnEntryChanged,
    /// An opener does not open its commitment.
    BadOpening,
    /// The certified noise of a block is too large for the flooding noise.
    NoiseTooLarge,
    /// A session asked for an attempt that was used.
    AttemptUsed,
    /// Signers disagree on the batch.
    Disagreement,
    /// A request names another batch.
    WrongBatch,
    /// The caller approved another key or set of signers than the batch's, or the key file of another report.
    NotApproved,
    /// The share lacks the mark or committee that the call needs, or the stored bytes are not its mark.
    NotMarked,
    /// A tag is not the one due, so another participant holds another view.
    BadTag,
    /// The lists of new parties lie on no one polynomial of degree below the new threshold.
    SharesInconsistent,
    /// The lists' values at 0 are not small, so the dealt shares are not shares of the opening key.
    SharesFalse,
}
