//! The calls into ML-KEM-1024 and ML-DSA.
pub use crate::wire::{CAPSULE, SIGNATURE, VERIFYING};
pub use kem::Secret;
pub use mldsa::PublicKey;
use mldsa::Set;

const KEM: kem::Set = kem::Set::MlKem1024;

/// A signing key of ML-DSA-65 or ML-DSA-87. It lies on the heap, so that a move leaves no copy.
pub struct SigningKey(pub(crate) Box<mldsa::SigningKey>, Set);

/// The encapsulation key of a seed.
pub fn kem_key(seed: &[u8; 64]) -> Vec<u8> {
    let key = kem::public_key(KEM, seed);
    ct::open_slice(&key);
    key
}

/// The input check on an encapsulation key, with the test for blocks of zeros. Each listed, posted or certified key
/// passes it before it is held.
pub fn kem_key_valid(ek: &[u8]) -> bool {
    kem::valid_key(KEM, ek)
}

/// Encaps_internal on the coins m, under a key that passed kem_key_valid.
pub fn encapsulate(ek: &[u8], m: &[u8; 32]) -> Option<(Vec<u8>, Secret)> {
    kem::encapsulate_checked(KEM, ek, m)
}

/// The expanded decapsulation key of a seed.
pub fn kem_expanded(seed: &[u8; 64]) -> zeroize::Zeroizing<Vec<u8>> {
    kem::expanded_key(KEM, seed)
}

/// Decaps under an expanded key.
pub fn decapsulate(dk: &[u8], ciphertext: &[u8]) -> Option<Secret> {
    kem::decapsulate_expanded(KEM, dk, ciphertext)
}

fn pair(set: Set, seed: &[u8; 32]) -> Option<(SigningKey, Vec<u8>)> {
    let (mut pk, mut sk) = (vec![0; set.pk_len()], zeroize::Zeroizing::new(vec![0; set.sk_len()]));
    if !mldsa::keygen(set, seed, &mut pk, &mut sk) || !mldsa::listed::filled(set, &pk) {
        return None;
    }
    Some((SigningKey(Box::new(mldsa::SigningKey::expand(set, &sk)?), set), pk))
}

/// The ML-DSA-65 pair of a seed, with the public key encoded.
pub fn lasting_pair(seed: &[u8; 32]) -> Option<(SigningKey, Vec<u8>)> {
    pair(Set::MlDsa65, seed)
}

/// The ML-DSA-87 pair of a seed.
pub fn phase_pair(seed: &[u8; 32]) -> Option<(SigningKey, Vec<u8>)> {
    pair(Set::MlDsa87, seed)
}

/// A public key of ML-DSA-65, expanded. None for a blank key, under which anyone signs.
pub fn lasting_key(pk: &[u8]) -> Option<PublicKey> {
    if !mldsa::listed::filled(Set::MlDsa65, pk) {
        return None;
    }
    PublicKey::expand(Set::MlDsa65, pk)
}

/// A public key of ML-DSA-87, expanded.
pub fn phase_key(pk: &[u8]) -> Option<PublicKey> {
    PublicKey::expand(Set::MlDsa87, pk)
}

/// ML-DSA.Sign.
pub fn sign(key: &SigningKey, context: &[u8], message: &[u8], rnd: &[u8; 32]) -> Option<Vec<u8>> {
    let mut sig = vec![0; key.1.sig_len()];
    if key.0.sign(context, message, rnd, &mut sig) { Some(sig) } else { None }
}

/// ML-DSA.Verify.
pub fn verify(key: &PublicKey, context: &[u8], message: &[u8], sig: &[u8]) -> bool {
    key.verify(context, message, sig)
}
