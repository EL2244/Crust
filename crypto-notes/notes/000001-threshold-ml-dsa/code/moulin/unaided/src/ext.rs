//! The calls into ML-KEM-1024, on bytes.
use kem::Set::MlKem1024;

use crate::secret::Secret;

/// The bytes of an encapsulation key and of a ciphertext.
pub const KEM_KEY: usize = 1_568;
pub const KEM_CIPHERTEXT: usize = 1_568;

fn seed_of(bytes: &[u8]) -> Secret<[u8; 64]> {
    let mut seed = Secret::new([0; 64]);
    seed.copy_from_slice(bytes);
    seed
}

/// The encapsulation key of a seed of 64 bytes.
pub fn kem_public(seed: &[u8]) -> Vec<u8> {
    kem::public_key(MlKem1024, &seed_of(seed))
}

/// A ciphertext and its secret of 32 bytes, if the key passes FIPS 203's input check and is not blank.
pub fn encapsulate(key: &[u8], random: &[u8; 32]) -> Option<(Vec<u8>, Secret<Vec<u8>>)> {
    let (ciphertext, secret) = kem::encapsulate(MlKem1024, key, random)?;
    Some((ciphertext, Secret::new(secret.to_vec())))
}

/// The secret in a ciphertext, if it passes FIPS 203's input check.
pub fn decapsulate(seed: &[u8], ciphertext: &[u8]) -> Option<Secret<Vec<u8>>> {
    let secret = kem::decapsulate(MlKem1024, &seed_of(seed), ciphertext)?;
    Some(Secret::new(secret.to_vec()))
}
