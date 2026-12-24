//! Calls into outside crates, on bytes: ML-KEM-1024 (FIPS 203) through the crate kem, for the pair keys of key
//! generation. The tie to Lean leaves its functions opaque.

/// Bytes of an encapsulation key of ML-KEM-1024.
pub const EK_LEN: usize = 1568;
/// Bytes of a ciphertext of ML-KEM-1024.
pub const CT_LEN: usize = 1568;

/// A shared key, wiped on drop.
pub type Secret = zeroize::Zeroizing<[u8; 32]>;

const SET: kem::Set = kem::Set::MlKem1024;

/// The encapsulation key of the decapsulation key that the seed (d, then z) gives.
pub fn public_key(seed: &[u8; 64]) -> Vec<u8> {
    kem::public_key(SET, seed)
}

/// A ciphertext and the shared key, or None if ek fails the checks of FIPS 203, section 7.2, or is blank.
pub fn encapsulate(ek: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, Secret)> {
    kem::encapsulate(SET, ek, coins)
}

/// The shared key of a ciphertext under the seed's key, or None for a ciphertext of another length. An altered
/// ciphertext gives a key unrelated to the sender's.
pub fn decapsulate(seed: &[u8; 64], ciphertext: &[u8]) -> Option<Secret> {
    kem::decapsulate(SET, seed, ciphertext)
}
