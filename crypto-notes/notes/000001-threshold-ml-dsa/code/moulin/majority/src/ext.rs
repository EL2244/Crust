//! The calls into ML-KEM-1024, on bytes.
use kem::Set::MlKem1024;

/// The encapsulation key of a seed, of 1,568 bytes.
pub fn kem_key(seed: &[u8; 64]) -> Vec<u8> {
    kem::public_key(MlKem1024, seed)
}

/// A ciphertext to this key and its secret, or None if the key fails the checks of FIPS 203. A key whose vector t is 0,
/// as in a line that was left blank, passes these checks and hides nothing, so kem refuses each key with a block of
/// zeros in t. No test finds each key under which others can read.
pub fn encapsulate(key: &[u8], coins: &[u8; 32]) -> Option<([u8; 1_568], [u8; 32])> {
    let (ciphertext, secret) = kem::encapsulate(MlKem1024, key, coins)?;
    Some((ciphertext.try_into().ok()?, *secret))
}

/// The secret in a ciphertext, under the key of a seed. Each ciphertext of this length gives one.
pub fn decapsulate(seed: &[u8; 64], ciphertext: &[u8; 1_568]) -> [u8; 32] {
    kem::decapsulate(MlKem1024, seed, ciphertext).map_or([0; 32], |secret| *secret)
}
