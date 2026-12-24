//! Calls into crates outside this one, on bytes: ML-DSA-87 identity keys and ML-KEM-1024, by way of code/rime's parts.
use crate::Digest;
use crate::Key;
use crate::wipe::Wiped;
use rime::parts;

/// Bytes of an identity key, of a signature under it, and of a key or ciphertext of ML-KEM-1024.
pub(crate) const IDENTITY: usize = 2592;
pub(crate) const SIGNATURE: usize = 4627;
pub(crate) const KEM: usize = 1568;

/// The ML-DSA-87 public key of a seed. It is empty in the event, of chance under 2^-252, that the key cannot be made.
pub(crate) fn identity(seed: &Key) -> Vec<u8> {
    parts::identity(seed)
}
/// The ML-DSA-87 signature under the key of a seed, unless no attempt passes.
pub(crate) fn sign(seed: &Key, ctx: &[u8], msg: &[u8], rnd: &Key) -> Option<Vec<u8>> {
    parts::sign(seed, ctx, msg, rnd)
}
/// ML-DSA-87.Verify, false for a blank key.
pub(crate) fn verify(vk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    parts::verify(vk, ctx, msg, sig)
}
/// ML-DSA-65.Verify of the crate mldsa, which the coordinator runs on each signature that it gives out.
pub(crate) fn verify_stock(pk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    parts::verify_stock(mldsa::Set::MlDsa65, pk, ctx, msg, sig)
}
/// The encapsulation key of a seed d || z.
pub(crate) fn kem_public(dz: &Digest) -> Vec<u8> {
    parts::kem_public(dz)
}
/// The check of FIPS 203 on an encapsulation key, and the test for blank keys.
pub(crate) fn kem_valid(ek: &[u8]) -> bool {
    parts::kem_valid(ek)
}
/// The ciphertext and the shared key, for an encapsulation key that passed its check.
pub(crate) fn encaps(ek: &[u8], coins: &Key) -> (Vec<u8>, Wiped<Key>) {
    let mut key = Wiped::new([0; 32]);
    let ct = parts::encaps(ek, coins, &mut key.0);
    (ct, key)
}
/// The shared key, for a ciphertext of its length.
pub(crate) fn decaps(dz: &Digest, ct: &[u8]) -> Wiped<Key> {
    let mut key = Wiped::new([0; 32]);
    parts::decaps(dz, ct, &mut key.0);
    key
}
