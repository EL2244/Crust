//! The check of a signature, by the crate `mldsa`.

use mldsa::params::Set;

/// ML-DSA-65 `Verify` of FIPS 204 with the empty context string. It is false on inputs of a wrong
/// length, and under a blank key, under which anyone signs.
pub fn verify(key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    mldsa::listed::filled(Set::MlDsa65, key)
        && mldsa::verify::verify(Set::MlDsa65, key, &[], message, signature)
}
