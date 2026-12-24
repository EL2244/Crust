//! The stateless signer for four parties: a robust threshold signer for ML-DSA-65 with three of four parties and one
//! corrupt, whose signatures are stock signatures, one for each message.
//!
//! Each secret is a sum of four pieces modulo q. Every party but j holds seed k_j and piece j of the key. Any
//! three parties run the dealt adder of Nunatak, the three-party signer: a dealer adds the indices of two pieces, and
//! two evaluators know the others and the public shift. Piece j of a nonce or attempt comes from k_j and the
//! message, so each message has one signature. An item's tag masks read the message too. Each mask, pad and
//! share of a round reads a hash V of the session so far, so a party asked again on a changed input answers
//! under fresh masks. A party keeps no state between requests but its stored keys; a coordinator goes through
//! triples until one signs. Design: proofs/stateless-four.md. Specification: specs/nunatak-stateless.md.
//!
//! Parties are numbered 0 to 3. A seed and a key piece are named by the party that lacks them.
#![forbid(unsafe_code)]

pub mod adder;
pub mod bytes;
pub mod check;
pub mod code;
pub mod coordinator;
pub mod engine;
pub mod ext;
pub mod extension;
pub mod keygen;
pub mod keys;
pub mod link;
pub mod oracle;
pub mod params;
pub mod party;
pub mod pieces;
pub mod reference;
pub mod sign;
pub mod tags;
pub mod wiped;

/// Why a party stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// A message or request has the wrong length, or a value lies out of its range.
    Malformed,
    /// A session breaks its rules, gives the party no role or runs out of order, or a coordinator's schedule, order
    /// of triples, context, message or fresh bytes are out of range.
    Order,
    /// A MAC on a link fails, a slot does not match what was sent or received, or a message is missing or not due.
    Link,
    /// A fact that the session needs is missing, or a given fact carries no valid cookie or pair of MACs.
    Fact,
    /// A distributed proof fails.
    Proof,
    /// A tag or eta's MAC fails; in key generation, too few MACs hold on an opening or key tags are absent.
    Tag,
    /// A claim about a test is false, an entry is missing, or the cubes of key generation give no factors.
    Claim,
    /// The assembled signature does not verify.
    Verify,
    /// The party holds no cached state for this request; the coordinator sends the whole transcript.
    Cache,
    /// Stored keys, a disk, a key to import or a public key do not decode or fit, or the session needs a key that they
    /// lack; in key generation, a coordinator's fresh bytes are zeros, or an identity signature fails its tests.
    Key,
    /// The session names a message that the caller did not approve, or the caller's context and message have no form.
    Unapproved,
}

impl From<nunatak::Abort> for Abort {
    /// A refusal of nunatak's proof: a failed check is a failed proof, and anything else a malformed input.
    fn from(e: nunatak::Abort) -> Abort {
        match e {
            nunatak::Abort::Proof => Abort::Proof,
            _ => Abort::Malformed,
        }
    }
}
