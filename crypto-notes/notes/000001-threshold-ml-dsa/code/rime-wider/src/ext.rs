//! The calls into crates outside this one, on bytes: ML-KEM-1024, which carries each party's seeds to it, and ML-DSA-87
//! identity keys and signatures from a seed, with which parties sign what they echo and certify in key generation.
use crate::Key;
use crate::keygen::IDENTITY;
use crate::keygen::SIGNATURE;
pub(crate) use crate::params::KEM;
use crate::wipe::Wiped;
use crate::wipe::cut;
use kem::Set::MlKem1024;
use mldsa::Set::MlDsa87;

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

/// The public key of ML-DSA-87 of a 32-byte seed. It is empty in the event, of chance under 2^-252, that the key cannot
/// be made, and no description decodes with an empty key.
pub(crate) fn identity(seed: &Key) -> Vec<u8> {
    let (mut pk, mut sk) = (vec![0; IDENTITY], Wiped::new(vec![0; 4896]));
    if mldsa::keygen(MlDsa87, seed, &mut pk, &mut sk.0) { pk } else { Vec::new() }
}

/// The hedged signature of FIPS 204 under the key of a seed, or None in the event, of chance under 2^-200, that no
/// attempt passes. It wipes the public key too, which a fault can strike.
pub(crate) fn sign(seed: &Key, ctx: &[u8], msg: &[u8], rnd: &Key) -> Option<Vec<u8>> {
    let (mut pk, mut sk) = (Wiped::new(vec![0; IDENTITY]), Wiped::new(vec![0; 4896]));
    let made = mldsa::keygen(MlDsa87, seed, &mut pk.0, &mut sk.0);
    let mut sig = vec![0; SIGNATURE];
    if made && mldsa::sign(MlDsa87, &sk.0, ctx, msg, rnd, &mut sig) { Some(sig) } else { None }
}

/// ML-DSA.Verify, false for a key or signature of another length and for a blank key, under which anyone signs.
pub(crate) fn verify(vk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    mldsa::listed::filled(MlDsa87, vk) && mldsa::verify(MlDsa87, vk, ctx, msg, sig)
}
