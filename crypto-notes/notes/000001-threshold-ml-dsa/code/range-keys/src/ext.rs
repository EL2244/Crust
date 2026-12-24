//! Calls into other crates.
use crate::shape::{CT_LEN, STACK};

/// The encapsulation key of ML-KEM-1024 on a seed.
pub fn kem_key(seed: &[u8; 64]) -> Vec<u8> {
    ct::wiped!(STACK, { kem::public_key(kem::Set::MlKem1024, seed) })
}

/// A ciphertext and its secret, or None for a malformed or blank key.
pub fn encapsulate(key: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, [u8; 32])> {
    match kem::encapsulate(kem::Set::MlKem1024, key, coins) {
        Some((ciphertext, secret)) => Some((ciphertext, *secret)),
        None => None,
    }
}

/// The secret of a ciphertext under the key of this seed.
pub fn decapsulate(seed: &[u8; 64], ciphertext: &[u8; CT_LEN]) -> [u8; 32] {
    *kem::decapsulate(kem::Set::MlKem1024, seed, ciphertext).expect("the type fixes the length")
}

/// Declares a test on secret bytes public.
pub fn open(test: bool) -> bool {
    ct::open(test)
}

/// The checks of FIPS 203 on an encapsulation key, and the test for blank keys.
pub fn valid_key(key: &[u8]) -> bool {
    kem::valid_key(kem::Set::MlKem1024, key)
}
