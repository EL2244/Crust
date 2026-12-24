//! This crate implements Nunatak: a threshold signer for ML-DSA-65 with two of three parties, whose signatures are
//! stock signatures.
//!
//! Each secret is a sum of three pieces modulo q, and each piece is known to two parties. Before the message, one
//! party (the dealer) helps the other two (the signers) round a shared nonce and its commitment, in a binary adder
//! whose every message a distributed proof checks. After the message, the two signers open linear values, test
//! them in public, and authenticate them with tags that the dealer made. The specification is specs/nunatak.md, whose
//! sections the comments cite.
//!
//! The parties are numbered 0, 1 and 2. A pair key and a key piece are named by the party that lacks them, so piece
//! i is held by the two others. In a batch with roles (dealer D, first signer E1, second signer E2), piece A is the
//! one that E2 lacks, B the one that E1 lacks, and C the one that D lacks.
//!
//! **Names.** The code mostly takes the names of proofs/nunatak.md, and the specification has others for these:
//!
//! | In the code | In the specification |
//! |-|-|
//! | seed J | the pair key K_J |
//! | the nonces n1 and n2 of a batch, n_i of a key generation | the fresh strings n_E1 and n_E2, n_i |
//! | eta, the mask on w1 | nu |
//! | tau_A and tau_B, the tags of messages 3 and 4 | phi_A and phi_B |
//! | beta, in the key (Delta, beta) of a one-time MAC | zeta |
//! | I(X), an index | Ix_b(X) |
//! | arcs | the 8 values of g, or the 16 of w1 |
//! | P | the prover |
//! | omega_j, rho_i | the weight wt_j, the point pt_i |
//! | Psi, G | G_1, and G_i of a later level |
//! | eta in proof.rs | the claim cl |
//! | (u', z1') and (v', z2') | the final pairs of V1 and V2 |
//! | g_i, H' | the digest dg_i, Chain |
//! | seal in keygen.rs | the piece hash |
//! | seal in engine.rs | the pad and MAC of the dealer's part |
//! | the dealer of an import | the owner |
//! | identity, the secret that new and import take | id_i |
//! | keys, the public identity keys that new and import take | ik_0, ik_1 and ik_2 |
//! | the digest of a run, a reply of bind | rd, Bd_i |
//! | V, r+ and r- | the terms of Window, which the specification writes out |
//!
//! BETA, OMEGA and TAU in params.rs, and the key's rho in keygen.rs, keep their meaning of FIPS 204.
//!
//! **Forms.** The code keeps to the forms that the translation to Lean takes: index loops, and no closure or iterator
//! chain. No loop may return early, so a loop over steps that can fail carries a flag. Some such loops skip
//! the steps after a failure and return its reason; others, as in keygen.rs, run on and return a fixed one.
//!
//! **Modules.** A caller needs party, keygen, store and [Plan]. Only Party keeps the rules of use, so the steps below it
//! (adder, engine, online, proof, tags) are public under the feature parts alone, for the tests of each step and for
//! the crates of related forms, which turn it on for a whole build. Constants, arithmetic, oracles and samplers
//! (params, field, pieces, hash, draw) send nothing and are public.
#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "parts"), allow(dead_code))]

#[cfg(feature = "parts")]
pub mod adder;
#[cfg(not(feature = "parts"))]
mod adder;
pub mod draw;
#[cfg(feature = "parts")]
pub mod engine;
#[cfg(not(feature = "parts"))]
mod engine;
mod ext;
pub mod field;
pub mod hash;
pub mod keygen;
#[cfg(feature = "parts")]
pub mod online;
#[cfg(not(feature = "parts"))]
mod online;
pub mod params;
pub mod party;
pub mod pieces;
#[cfg(feature = "parts")]
pub mod proof;
#[cfg(not(feature = "parts"))]
mod proof;
pub mod store;
#[cfg(feature = "parts")]
pub mod tags;
#[cfg(not(feature = "parts"))]
mod tags;

pub use engine::{OldNonce, Plan};

/// Why a step refused its input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// A message has the wrong length, or a value lies out of its range.
    Malformed,
    /// A message belongs to another batch, attempt, key, run, step or roles, or names what the party does not hold,
    /// such as an attempt or a nonce that it has forgotten; or a call comes out of turn.
    Order,
    /// A MAC on a link or between the signers fails.
    Mac,
    /// A tag of the dealer fails: on a coin, on eta, or on a response.
    Tag,
    /// A distributed proof fails.
    Proof,
    /// A batch has run already, an attempt is used, a nonce is spent, a plan or a start names a busy nonce, or a start
    /// names a nonce of the batch in work; or E1 has fewer attempts ready than it starts at once.
    Used,
    /// After a release, E1's own test fails, a division by 8 in z is not exact, or the signature does not verify.
    Verify,
    /// The two holders of a piece gave different values of it or different piece hashes, or an import's pieces give
    /// another pk or t0 than its owner's.
    Key,
}

/// The roles of a batch: party numbers for the dealer and the two signers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Roles {
    /// D.
    pub dealer: usize,
    /// E1, which speaks first in signing.
    pub first: usize,
    /// E2.
    pub second: usize,
}

impl Roles {
    /// The roles, or None unless they are 0, 1 and 2 in some order.
    pub fn new(dealer: usize, first: usize, second: usize) -> Option<Roles> {
        let roles = Roles { dealer, first, second };
        if roles.valid() { Some(roles) } else { None }
    }

    /// Whether the roles are 0, 1 and 2 in some order. The fields are public, so a caller can build roles that
    /// are not.
    pub fn valid(&self) -> bool {
        let (d, f, s) = (self.dealer, self.first, self.second);
        d < 3 && f < 3 && s < 3 && d != f && d != s && f != s
    }

    /// The piece A of D and E1, named by E2.
    pub fn a(&self) -> usize {
        self.second
    }

    /// The piece B of D and E2, named by E1.
    pub fn b(&self) -> usize {
        self.first
    }

    /// The piece C of E1 and E2, named by D.
    pub fn c(&self) -> usize {
        self.dealer
    }

    /// One byte: 3 dealer + first, from 1 to 7.
    pub fn byte(&self) -> u8 {
        (3 * self.dealer + self.first) as u8
    }

    /// The roles of a byte, or None.
    pub fn from_byte(b: u8) -> Option<Roles> {
        let (dealer, first) = (b as usize / 3, b as usize % 3);
        // Two distinct numbers below 3 sum to at most 3, so the third is never negative.
        if dealer < 3 && dealer != first { Roles::new(dealer, first, 3 - dealer - first) } else { None }
    }
}

/// Code outside the crate reaches the steps below Party under the feature parts alone.
///
#[cfg_attr(not(feature = "parts"), doc = "```compile_fail,E0603")]
#[cfg_attr(feature = "parts", doc = "```")]
/// use nunatak::adder::deal;
/// ```
///
#[cfg_attr(not(feature = "parts"), doc = "```compile_fail,E0603")]
#[cfg_attr(feature = "parts", doc = "```")]
/// use nunatak::engine::open_first;
/// ```
///
#[cfg_attr(not(feature = "parts"), doc = "```compile_fail,E0603")]
#[cfg_attr(feature = "parts", doc = "```")]
/// use nunatak::online::start;
/// ```
///
#[cfg_attr(not(feature = "parts"), doc = "```compile_fail,E0603")]
#[cfg_attr(feature = "parts", doc = "```")]
/// use nunatak::proof::Prover;
/// ```
///
#[cfg_attr(not(feature = "parts"), doc = "```compile_fail,E0603")]
#[cfg_attr(feature = "parts", doc = "```")]
/// use nunatak::tags::key_tags;
/// ```
#[cfg(doctest)]
struct Steps;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_byte_gives_roles_or_none_and_never_panics() {
        let mut count = 0;
        for b in 0..=255u8 {
            if let Some(r) = Roles::from_byte(b) {
                assert_eq!(r.byte(), b);
                count += 1;
            }
        }
        assert_eq!(count, 6);
    }
}
