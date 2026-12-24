//! The schemes against which the constructions are measured: FROST, threshold and aggregate BLS,
//! and a plain list of stock ML-DSA-65 signatures.

#![forbid(unsafe_code)]

pub mod bls;
pub mod bls_keygen;
pub mod frost;
pub mod frost_keygen;
pub mod list;

mod bitmap;
#[cfg(all(test, target_os = "linux"))]
#[path = "../tests/dead/mod.rs"]
mod dead;

use sha2::{Digest, Sha512};

/// Why a call refused its input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The threshold, or the number of signers, is out of range.
    Threshold,
    /// A message has the wrong length or encoding, or does not fit the session.
    Malformed,
    /// A value from this party (counted from 1) is false. When a party reports it, the coordinator
    /// may have changed the value on its way.
    Cheater(u16),
    /// A signature or certificate does not verify.
    Invalid,
}

/// The error for a message of a false length in a key generation, from a sender counted from 0.
/// A party that has refused sends nothing, so an empty message names nobody.
pub(crate) fn misfit(sender: usize, message: &[u8]) -> Error {
    if message.is_empty() { Error::Malformed } else { Error::Cheater(sender as u16 + 1) }
}

/// SHA-512 of the parts in turn.
pub(crate) fn hash(parts: &[&[u8]]) -> [u8; 64] {
    let mut state = Sha512::new();
    for part in parts {
        state.update(part);
    }
    state.finalize().into()
}

/// A seed for a library's generator, from a seed of the caller under a label and a setting, so that one
/// seed gives unrelated keys in other settings and other calls.
pub(crate) fn derive(label: &[u8], seed: &[u8; 32], setting: &[u16]) -> [u8; 32] {
    let mut bytes = Vec::with_capacity(2 * setting.len());
    for value in setting {
        bytes.extend_from_slice(&value.to_le_bytes());
    }
    let wide = hash(&[label, seed, &bytes]);
    let mut derived = [0; 32];
    derived.copy_from_slice(&wide[..32]);
    derived
}
