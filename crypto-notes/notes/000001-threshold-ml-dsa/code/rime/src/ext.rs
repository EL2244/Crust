//! Calls into crates outside this one, on bytes: ML-DSA-87 keys and signatures from a seed (identity keys, session keys
//! of the open form) and its Verify, and ML-KEM-1024 for private messages of key generation and repair. The
//! coordinator's assembly of an ML-DSA signature calls no hash and uses mldsa directly (coordinator.rs, group.rs);
//! fips.rs, arith.rs and hash.rs use its ring and sponge.
use crate::Key;
use crate::params::IDENTITY;
use crate::params::SIGNATURE;
use crate::wipe::Wiped;
use crate::wipe::cut;
use kem::Set::MlKem1024;
use mldsa::Set::MlDsa87;

/// The public key of ML-DSA-87 of a 32-byte seed. It is empty in the event, of chance under 2^-252, that the key cannot
/// be made, and no description or message decodes with an empty key.
pub(crate) fn identity(seed: &Key) -> Vec<u8> {
    let (mut pk, mut sk) = (vec![0; IDENTITY], Wiped::new(vec![0; 4896]));
    if mldsa::keygen(MlDsa87, seed, &mut pk, &mut sk.0) { pk } else { Vec::new() }
}
/// The hedged signature of FIPS 204 (Algorithm 2) under the key of a seed, with the given randomness, or None in the
/// event, of chance under 2^-150, that no attempt of 1,000 passes or that verify would refuse the key as blank. It wipes
/// the public key too, which a fault can strike.
pub(crate) fn sign(seed: &Key, ctx: &[u8], msg: &[u8], rnd: &Key) -> Option<Vec<u8>> {
    let (mut pk, mut sk) = (Wiped::new(vec![0; IDENTITY]), Wiped::new(vec![0; 4896]));
    let made = mldsa::keygen(MlDsa87, seed, &mut pk.0, &mut sk.0);
    let mut sig = vec![0; SIGNATURE];
    if made && mldsa::listed::filled(MlDsa87, &pk.0) && mldsa::sign(MlDsa87, &sk.0, ctx, msg, rnd, &mut sig) {
        Some(sig)
    } else {
        None
    }
}
/// ML-DSA.Verify, false for a key or signature of another length and for a blank key, under which anyone signs.
pub(crate) fn verify(vk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    mldsa::listed::filled(MlDsa87, vk) && mldsa::verify(MlDsa87, vk, ctx, msg, sig)
}
/// ML-DSA.Verify at the set of the group's key, which the coordinator runs on each signature that it gives out.
pub(crate) fn verify_stock(set: mldsa::Set, pk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    mldsa::verify(set, pk, ctx, msg, sig)
}
/// The encapsulation key of a 64-byte seed d || z.
pub(crate) fn kem_public(dz: &[u8; 64]) -> Vec<u8> {
    kem::public_key(MlKem1024, dz)
}
/// The check of FIPS 203 on an encapsulation key, and the test for blank keys.
pub(crate) fn kem_valid(ek: &[u8]) -> bool {
    kem::valid_key(MlKem1024, ek)
}
/// The ciphertext and the shared key, for an encapsulation key that passed its check.
pub(crate) fn encaps(ek: &[u8], coins: &Key) -> (Vec<u8>, Wiped<Key>) {
    let (ct, key) = kem::encapsulate(MlKem1024, ek, coins).expect("the key passed its check");
    #[cfg(test)]
    crate::wipe::noted::bytes(&key[..]);
    (ct, cut(&key[..], 0))
}
/// The shared key, for a ciphertext of its length.
pub(crate) fn decaps(dz: &[u8; 64], ct: &[u8]) -> Wiped<Key> {
    let key = kem::decapsulate(MlKem1024, dz, ct).expect("the ciphertext has its length");
    #[cfg(test)]
    crate::wipe::noted::bytes(&key[..]);
    cut(&key[..], 0)
}
