//! ML-KEM-1024, on bytes: the one outside scheme that the crate calls.
use alloc::vec::Vec;
use kem::Set;

/// Bytes of an encapsulation key.
pub const KEY_BYTES: usize = 1568;
/// Bytes of a ciphertext.
pub const CIPHERTEXT_BYTES: usize = 1568;

/// The encapsulation key of a seed of 64 bytes.
pub fn kem_key(seed: &[u8; 64]) -> Vec<u8> {
    kem::public_key(Set::MlKem1024, seed)
}

/// A ciphertext under a key and its shared secret, or None if the bytes are no encapsulation key or a blank one.
pub fn encapsulate(key: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, [u8; 32])> {
    let (ciphertext, secret) = kem::encapsulate(Set::MlKem1024, key, coins)?;
    Some((ciphertext, *secret))
}

/// The shared secret of a ciphertext under the key of a seed, or None for another length.
pub fn decapsulate(seed: &[u8; 64], ciphertext: &[u8]) -> Option<[u8; 32]> {
    let secret = kem::decapsulate(Set::MlKem1024, seed, ciphertext)?;
    Some(*secret)
}
