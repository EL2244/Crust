//! Signed lists, and one way to prove and check in each form of a build.
#![allow(dead_code, reason = "each target uses a part")]
#[path = "../../../flat-verify/tests/kit/mod.rs"]
mod verify;
pub use verify::*;
pub mod cheats;

use flat_prove::{Error, Pool, Signature};
use flat_verify::{Refused, Runner};
use harness::seed::Seeds;

/// A list of keys, of which some sign one text.
#[derive(Clone)]
pub struct Signed {
    pub keys: Vec<Key>,
    pub indices: Vec<usize>,
    pub message: Vec<u8>,
    pub signatures: Vec<Signature>,
}
impl Signed {
    pub fn new(seeds: Seeds, s: usize, n: usize, text: &[u8]) -> Self {
        let indices = spread(s, n);
        let sign = |j: usize| signer(seeds, indices[j]).sign(CONTEXT, text).try_into().unwrap();
        Self { keys: keys(seeds, n), signatures: Pool.map(s, sign), indices, message: message(text) }
    }
}
/// What the prover of a form holds for a list.
#[allow(clippy::large_enum_variant, reason = "a test makes a few")]
pub enum Setup {
    #[cfg(not(feature = "gf192"))]
    Held(flat_verify::Kind, flat_verify::Held, flat_prove::Prover),
    #[cfg(not(feature = "gf128"))]
    Registered(flat_verify::registered::KeyTable, flat_prove::registered::Prover),
}
impl Setup {
    /// Hold or Derive.
    pub fn new(form: Form, keys: &[Key]) -> Self {
        match form {
            #[cfg(not(feature = "gf192"))]
            Form::Held(kind) => {
                Self::Held(kind, flat_verify::Held::hold(keys, &Pool).unwrap(), <_>::default())
            }
            #[cfg(not(feature = "gf128"))]
            Form::Registered => Self::Registered(
                flat_verify::registered::KeyTable::derive(keys, &Pool).unwrap(),
                <_>::default(),
            ),
        }
    }
    pub fn aggregate(&self, v: &Signed) -> Result<Vec<u8>, Error> {
        let (keys, indices) = (&v.keys[..], &v.indices[..]);
        let signatures = &v.signatures.iter().collect::<Vec<_>>();
        match self {
            #[cfg(not(feature = "gf192"))]
            Self::Held(kind, held, prover) => {
                let messages = flat_verify::Messages::One(&v.message);
                prover.aggregate(*kind, flat_prove::Votes { keys, held, indices, messages, signatures })
            }
            #[cfg(not(feature = "gf128"))]
            Self::Registered(key_table, prover) => {
                let message = &v.message;
                prover.aggregate(flat_prove::registered::Votes {
                    keys,
                    key_table,
                    indices,
                    message,
                    signatures,
                })
            }
        }
    }
    pub fn check(&self, message: &[u8], object: &[u8], run: &impl Runner) -> Result<Vec<usize>, Refused> {
        match self {
            #[cfg(not(feature = "gf192"))]
            Self::Held(kind, held, _) => {
                flat_verify::verify(*kind, held, flat_verify::Messages::One(message), object, run)
            }
            #[cfg(not(feature = "gf128"))]
            Self::Registered(table, _) => {
                flat_verify::registered::verify(&table.id(), &table.header().bytes(), message, object, run)
            }
        }
    }
    /// The identifier and the header of a registered list.
    pub fn header(&self) -> Option<(Vec<u8>, Vec<u8>)> {
        match self {
            #[cfg(not(feature = "gf192"))]
            Self::Held(..) => None,
            #[cfg(not(feature = "gf128"))]
            Self::Registered(table, _) => Some((table.id().to_vec(), table.header().bytes())),
        }
    }
}
