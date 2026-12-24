//! Privacy Pass tokens (RFC 9576 to 9578) on the verifiable suites. An [`Issuer`] answers requests, an [`Origin`] checks
//! tokens and records them as spent, [`publish`] makes the list of keys that is distributed with clients. [`Client`] fetches tokens a
//! period ahead; [`OnDemand`] asks when a site asks, with less privacy. See examples/privacy_pass.rs and USE.md.
//!
//! Formats, rules and state machines are in sylvanite-tokens. This module adds the OPRF's keys, randomness, storage and
//! erasure, issuance on demand and the publisher's state. Times are seconds since 1970.

mod client;
mod demand;
mod lists;
mod servers;
mod steps;
mod store;

pub use client::{Client, Http, RecordFiles, Records, Settings};
pub use demand::{ON_DEMAND, OnDemand};
pub use lists::{History, Published, current_key, key_path, publish};
pub use logic::accept::Cell;
pub use servers::{Issuer, IssuerKey, Origin, OriginKey, Reply};
pub use store::{SpentFiles, SpentMemory, SpentStore};
/// For code/wasm, tests and benchmarks.
#[doc(hidden)]
pub use {demand::Ticket, steps::{Steps, defaults, failures}, sylvanite_tokens as logic};

use crate::scheme::{Entropy, Scheme};
use core::fmt;
use logic::kind::{Kind, kind};

pub const DIRECTORY_PATH: &str = "/.well-known/private-token-issuer-directory";
/// For how long a list serves, and the least time between the starts of two keys.
const WINDOW: u64 = 7 * 86400;

/// The system's clock.
pub fn now() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

/// V192, V192T (with extensions, which issuer and origin see) or B192 (31 tokens per request). The numbers are unregistered.
#[derive(Clone, Copy, Debug)]
pub struct TokenType {
    #[doc(hidden)]
    pub scheme: Scheme,
    #[doc(hidden)]
    pub kind: Kind,
}

impl TokenType {
    /// From the number on the wire.
    pub fn new(value: u16) -> Result<Self, Error> {
        let both = Scheme::from_code(value as u8).zip(kind(value));
        both.map(|(scheme, kind)| TokenType { scheme, kind }).ok_or(Error::Unsupported)
    }

    pub fn of<S: crate::Suite>() -> Result<Self, Error> {
        Self::new(0x5300 | S::ID as u16)
    }

    pub fn from_name(name: &str) -> Result<Self, Error> {
        Self::new(0x5300 | Scheme::from_name(name).ok_or(Error::Unsupported)?.code() as u16)
    }
}

fn text(ascii: Vec<u8>) -> String {
    String::from_utf8(ascii).expect("ASCII")
}

/// n random bytes; None if the generator fails.
fn draw(rng: &mut dyn Entropy, n: usize) -> Option<Vec<u8>> {
    let mut b = vec![0; n];
    (n == 0 || rng.fill(&mut b).is_ok()).then_some(b)
}

macro_rules! errors {
    ($($name:ident $text:literal)* ; $($oprf:ident)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[non_exhaustive]
        pub enum Error {
            $(#[doc = $text] $name,)*
            Oprf(crate::Error),
        }

        const OPRF: &[crate::Error] = &[$(crate::Error::$oprf),*];

        impl From<logic::error::Error> for Error {
            fn from(e: logic::error::Error) -> Self {
                match e {
                    $(logic::error::Error::$name => Error::$name,)*
                    logic::error::Error::Oprf(i) => OPRF.get(i as usize).map_or(Error::Malformed, |&e| Error::Oprf(e)),
                }
            }
        }

        impl From<Error> for logic::error::Error {
            fn from(e: Error) -> Self {
                match e {
                    $(Error::$name => Self::$name,)*
                    Error::Oprf(e) => Self::Oprf(OPRF.iter().position(|&x| x == e).unwrap_or(255) as u8),
                }
            }
        }

        impl fmt::Display for Error {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                match self {
                    $(Error::$name => f.write_str($text),)*
                    Error::Oprf(e) => e.fmt(f),
                }
            }
        }
    };
}

errors! {
    Malformed "malformed message"
    Unsupported "unsupported token type"
    Directory "issuer directory refused"
    NoKey "no valid issuer key"
    Extensions "extensions not allowed"
    Challenge "wrong challenge"
    Forged "invalid token"
    Spent "token already redeemed"
    Store "cannot read or write a record"
    Budget "too many failed sessions with this issuer"
    Empty "no stored token"
    Refused "the issuer refused the request"
    Network "a server could not be reached"
    ; Deserialize InvalidKey InvalidInput InvalidRequest Verify Blind KeyGen Rng Fault
}

impl From<crate::Error> for Error {
    fn from(e: crate::Error) -> Self {
        Error::Oprf(e)
    }
}

impl core::error::Error for Error {}
