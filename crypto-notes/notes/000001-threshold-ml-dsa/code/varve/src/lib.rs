//! A random seed for each view of a consensus protocol, from hashes, Shamir sharing, ML-KEM and ML-DSA.
//!
//! A committee prepares a public table ahead. Each vote on a view carries a short key that the table tests,
//! and any T = N - f votes give one seed, which fewer votes do not show.
#![forbid(unsafe_code)]
// Nested conditions stay apart, since that form translates to Lean.
#![allow(clippy::collapsible_if)]

pub mod count;
pub mod deal;
pub mod decode;
pub mod ext;
pub mod field;
pub mod hash;
#[cfg(feature = "lab")]
pub mod lab;
pub mod log;
pub mod open;
pub mod session;
pub mod setup;
pub mod source;
pub mod table;
pub mod tree;
pub mod wire;

pub use session::{Carry, Done, Member, Step, certified};
pub use setup::{Identity, Listing, Plan, Setup};
pub use table::{HashedHead, Head, Row, Table, Voter, padded, unpadded};

/// Why a member stops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// The delivery cannot be parsed.
    Malformed,
    /// Too few valid posts came for the next step.
    TooFew,
    /// The call does not fit the state, or this party's join is missing or comes from an earlier process.
    Order,
    /// All attempts of ML-DSA.Sign failed, or a second reading before a complaint found a fault of the machine.
    Signing,
}

/// The seed that T signers of finalize votes on one block name. One of them is honest and signed the seed that it
/// opened. The caller passes the values of distinct signers whose signatures passed. 32 zero bytes are no seed.
pub fn named(setup: &Setup, signed: &[[u8; 32]]) -> Option<[u8; 32]> {
    for i in 0..signed.len() {
        let mut count = 0;
        for l in 0..signed.len() {
            if signed[l] == signed[i] {
                count += 1;
            }
        }
        if count >= setup.t && signed[i] != [0; 32] {
            return Some(signed[i]);
        }
    }
    None
}
