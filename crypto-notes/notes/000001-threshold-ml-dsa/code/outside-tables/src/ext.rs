//! Calls into ML-KEM-1024, on bytes.
use kem::Set::MlKem1024;

/// The encapsulation key of a seed.
pub fn public_key(seed: &[u8; 64]) -> Vec<u8> {
    kem::lasting_key(MlKem1024, seed)
}

/// A ciphertext and its shared secret, or None if the bytes are no encapsulation key or a blank one.
pub fn encapsulate(key: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, kem::Secret)> {
    kem::encapsulate(MlKem1024, key, coins)
}

/// The shared secret of a ciphertext under the key of a seed, or None for another length.
pub fn decapsulate(seed: &[u8; 64], ciphertext: &[u8]) -> Option<kem::Secret> {
    kem::decapsulate(MlKem1024, seed, ciphertext)
}
