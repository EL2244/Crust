//! Calls into other crates.
use zeroize::Zeroizing;

/// The encapsulation key of ML-KEM-1024 on a seed.
pub fn public_key(seed: &[u8; 64]) -> Vec<u8> {
    kem::public_key(kem::Set::MlKem1024, seed)
}

/// A ciphertext and its secret, or None for a malformed or blank key.
pub fn seal(key: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, [u8; 32])> {
    match kem::encapsulate(kem::Set::MlKem1024, key, coins) {
        Some((ciphertext, secret)) => Some((ciphertext, *secret)),
        None => None,
    }
}

/// The secret of a ciphertext of the right length under the key of this seed.
pub fn unseal(seed: &[u8; 64], ciphertext: &[u8]) -> [u8; 32] {
    let secret = kem::decapsulate(kem::Set::MlKem1024, seed, ciphertext);
    *secret.unwrap_or(Zeroizing::new([0; 32]))
}

/// The checks of FIPS 203 on an encapsulation key, and the test for blank keys.
pub fn key_fits(key: &[u8]) -> bool {
    kem::valid_key(kem::Set::MlKem1024, key)
}
