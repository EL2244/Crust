//! The one call into an outside crate.
use sha2::{Digest, Sha512};

/// SHA-512 (FIPS 180-4).
pub(crate) fn sha512(input: &[u8]) -> [u8; 64] {
    Sha512::digest(input).into()
}
