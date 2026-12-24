//! The calls into crates outside this one, on bytes: ML-KEM-1024, which carries each piece to its party.
use crate::Key;
use crate::wipe::Wiped;
use crate::wipe::cut;
use kem::Set::MlKem1024;

/// Bytes of an encapsulation key, and of a ciphertext.
pub(crate) const KEM: usize = 1568;

/// The encapsulation key of a 64-byte seed.
pub(crate) fn kem_public(seed: &[u8; 64]) -> Vec<u8> {
    kem::public_key(MlKem1024, seed)
}

/// The check of FIPS 203 on an encapsulation key, and the test for blank keys.
pub(crate) fn kem_valid(ek: &[u8]) -> bool {
    kem::valid_key(MlKem1024, ek)
}

/// The ciphertext and the shared key, for an encapsulation key that passed its check.
pub(crate) fn encaps(ek: &[u8], coins: &Key) -> (Vec<u8>, Wiped<Key>) {
    let (ct, key) = kem::encapsulate(MlKem1024, ek, coins).expect("the key passed its check");
    (ct, cut(&key[..], 0))
}

/// The shared key, for a ciphertext of its length.
pub(crate) fn decaps(seed: &[u8; 64], ct: &[u8]) -> Wiped<Key> {
    cut(&kem::decapsulate(MlKem1024, seed, ct).expect("the ciphertext has its length")[..], 0)
}
