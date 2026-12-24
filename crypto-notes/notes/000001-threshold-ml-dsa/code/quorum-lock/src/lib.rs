//! The quorum lock: a payload of each party that opens only when T = N - f parties vote for one message.
//!
//! A dealer gives each party rows and columns of six random polynomials in two variables. A hash of the message
//! picks a combination of them. A vote shows the party's row of the combination and encrypts the payload under the
//! value at (0, i). Any T true rows for one message give every key, and rows for different messages do not add up.
#![forbid(unsafe_code)]

#[cfg(feature = "parts")]
pub mod field;
#[cfg(not(feature = "parts"))]
mod field;
#[cfg(feature = "lab")]
pub mod hash;
#[cfg(not(feature = "lab"))]
mod hash;
pub mod open;
#[cfg(feature = "parts")]
pub mod search;
#[cfg(not(feature = "parts"))]
mod search;
pub mod share;
pub mod stored;
pub mod vote;

pub use field::Elem;
pub use hash::{Digest, Salt, digest};
pub use open::{Opened, open};
pub use share::Share;
pub use stored::{deal, load};
pub use vote::Vote;

/// Calls for tests alone.
#[cfg(feature = "lab")]
pub mod lab {
    use crate::{Abort, Params};

    /// A setting with fewer multipliers or other tags. It is not secure.
    pub fn weakened(n: usize, payload: usize, terms: usize, tag: usize) -> Result<Params, Abort> {
        Params::weakened(n, payload, terms, tag)
    }
}

/// The most parties. The bound on hiding is computed up to this size.
pub const MAX_N: usize = 200;
/// The number K of multipliers.
pub const K: usize = 5;
/// The bytes of a tag.
pub const TAG: usize = 10;
/// The longest payload, in bytes.
pub const MAX_PAYLOAD: usize = 1 << 20;

/// Why a call gave no result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// The sizes form no setting.
    Params,
    /// A length or a field element is not of the form that the setting fixes, a stored share fails its check, or a
    /// seed is zero.
    Malformed,
    /// No test kept a polynomial, so the payloads stay closed.
    Closed,
}

/// A setting: N parties of which f may be corrupt, the number of multipliers, and the bytes of tags and payloads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    n: usize,
    f: usize,
    terms: usize,
    tag: usize,
    payload: usize,
}

impl Params {
    /// The design for n parties, with f = floor((n - 1) / 3).
    pub fn new(n: usize, payload: usize) -> Result<Params, Abort> {
        Params::weakened(n, payload, K, TAG)
    }

    /// A setting with fewer multipliers or other tags, for tests that show what these are for. It is not secure.
    pub(crate) fn weakened(n: usize, payload: usize, terms: usize, tag: usize) -> Result<Params, Abort> {
        if n == 0 || n > MAX_N || payload > MAX_PAYLOAD || terms > K || tag > 32 {
            return Err(Abort::Params);
        }
        Ok(Params { n, f: (n - 1) / 3, terms, tag, payload })
    }

    /// The number N of parties.
    pub fn n(&self) -> usize {
        self.n
    }

    /// The bound f on corrupt parties, which is the degree of a row.
    pub fn f(&self) -> usize {
        self.f
    }

    /// The quorum T = N - f, which is the number of coefficients of a column.
    pub fn t(&self) -> usize {
        self.n - self.f
    }

    /// The bytes of a vote.
    pub fn vote_len(&self) -> usize {
        40 + field::BYTES * (self.f + 1) + self.tag * self.n + self.payload
    }

    /// The bytes of the rows and columns of a share.
    pub fn share_len(&self) -> usize {
        field::BYTES * (self.terms + 1) * (self.n + 1)
    }
}
