//! The calls into other crates that key generation makes, on bytes: ML-KEM-1024, and ML-DSA-87 from a seed.
use crate::hash::Seed;
use kem::Set::MlKem1024;
use mldsa::Set::MlDsa87;
use zeroize::Zeroizing;

/// Bytes of an encapsulation key, and of a ciphertext.
pub const KEM: usize = 1568;
/// Bytes of an identity key.
pub const IDENTITY: usize = 2592;
/// Bytes of a signature under it.
pub const SIGNATURE: usize = 4627;

#[cfg(test)]
thread_local! {
    /// The call that gives no value on this thread: 1 for encaps, 2 for decaps and 3 for sign.
    pub(crate) static SILENT: core::cell::Cell<u8> = const { core::cell::Cell::new(0) };
}

/// The encapsulation key of a seed.
pub fn kem_public(seed: &[u8; 64]) -> Vec<u8> {
    kem::public_key(MlKem1024, seed)
}

/// The check of FIPS 203, section 7.2, and the test for blank keys.
pub fn kem_valid(ek: &[u8]) -> bool {
    kem::valid_key(MlKem1024, ek)
}

/// The ciphertext and the shared key, or None for a key that fails its check.
pub fn encaps(ek: &[u8], coins: &Seed) -> Option<(Vec<u8>, kem::Secret)> {
    #[cfg(test)]
    if SILENT.get() == 1 {
        return None;
    }
    kem::encapsulate(MlKem1024, ek, coins)
}

/// The shared key, or None for a ciphertext of another length.
pub fn decaps(seed: &[u8; 64], ct: &[u8]) -> Option<kem::Secret> {
    #[cfg(test)]
    if SILENT.get() == 2 {
        return None;
    }
    kem::decapsulate(MlKem1024, seed, ct)
}

/// The identity key of a seed. It is empty in the event, of chance under 2^-252, that it cannot be made.
pub fn identity(seed: &Seed) -> Vec<u8> {
    let (mut pk, mut sk) = (vec![0; IDENTITY], Zeroizing::new(vec![0; 4896]));
    if mldsa::keygen(MlDsa87, seed, &mut pk, &mut sk) { pk } else { Vec::new() }
}

/// The hedged signature under the key of a seed, or None in the event, of chance under 2^-200, that no attempt passes.
/// The key that it forms again is wiped, since a fault can make it differ from the listed one.
pub fn sign(seed: &Seed, ctx: &[u8], msg: &[u8], rnd: &Seed) -> Option<Vec<u8>> {
    #[cfg(test)]
    if SILENT.get() == 3 {
        return None;
    }
    let (mut pk, mut sk) = (Zeroizing::new(vec![0; IDENTITY]), Zeroizing::new(vec![0; 4896]));
    let made = mldsa::keygen(MlDsa87, seed, &mut pk, &mut sk);
    let mut sig = vec![0; SIGNATURE];
    if made && mldsa::sign(MlDsa87, &sk, ctx, msg, rnd, &mut sig) { Some(sig) } else { None }
}

/// ML-DSA.Verify, false for a key or signature of another length and for a blank key, under which anyone signs.
pub fn verify(vk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    mldsa::listed::filled(MlDsa87, vk) && mldsa::verify(MlDsa87, vk, ctx, msg, sig)
}
