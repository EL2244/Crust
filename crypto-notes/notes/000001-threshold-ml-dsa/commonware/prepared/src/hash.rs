//! The hashes of this crate: cSHAKE256 with one label for each use.

use varve::hash::{bytes, start};
use varve::wire::Digest;

/// The digest of a signed head.
pub fn head(signed: &[u8]) -> Digest {
    bytes(start(b"simplex-prepared/head", signed))
}

/// The digest of a bundle.
pub fn bundle(bundle: &[u8]) -> Digest {
    bytes(start(b"simplex-prepared/bundle", bundle))
}

/// The seed of the signing key for sessions.
pub fn signing(seed: &[u8; 32]) -> [u8; 32] {
    bytes(start(b"simplex-prepared/signing", seed))
}

/// The secret for sessions.
pub fn secret(seed: &[u8; 32]) -> [u8; 64] {
    bytes(start(b"simplex-prepared/secret", seed))
}
