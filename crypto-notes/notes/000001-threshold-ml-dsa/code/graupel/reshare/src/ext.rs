//! The calls into ML-KEM-1024.
use kem::Set;
use zeroize::Zeroizing;

const KEM: Set = Set::MlKem1024;

/// The encapsulation key of a seed.
#[inline(never)]
pub fn public_key(seed: &[u8; 64]) -> Vec<u8> {
    kem::public_key(KEM, seed)
}

/// Whether a key passes the checks of FIPS 203 and is not blank.
pub fn valid_key(key: &[u8]) -> bool {
    kem::valid_key(KEM, key)
}

/// A capsule to a valid key and its secret, from 32 bytes of coins.
pub fn encapsulate(key: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, Zeroizing<[u8; 32]>)> {
    kem::encapsulate(KEM, key, coins)
}

/// The secret of a capsule of the right length.
pub fn decapsulate(seed: &[u8; 64], capsule: &[u8]) -> Option<Zeroizing<[u8; 32]>> {
    kem::decapsulate(KEM, seed, capsule)
}
