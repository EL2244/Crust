//! Stock ML-DSA on bytes, for identity keys and for the last check of a verifier.
use mldsa::Set;

/// KeyGen on a seed. It gives the public and the secret key, and none for a key that verify would refuse.
pub fn keygen(set: Set, seed: &[u8; 32]) -> Option<(Vec<u8>, Vec<u8>)> {
    let mut public = vec![0; set.pk_len()];
    let mut secret = vec![0; set.sk_len()];
    let made = mldsa::keygen(set, seed, &mut public, &mut secret);
    if made && mldsa::listed::filled(set, &public) { Some((public, secret)) } else { None }
}

/// Sign, with 32 fresh bytes.
pub fn sign(set: Set, secret: &[u8], ctx: &[u8], message: &[u8], rnd: &[u8; 32]) -> Option<Vec<u8>> {
    let mut sig = vec![0; set.sig_len()];
    if mldsa::sign(set, secret, ctx, message, rnd, &mut sig) { Some(sig) } else { None }
}

/// Verify under a listed key, in frames of its own, which keeps those of its callers small. It is false for a blank key,
/// under which anyone signs.
#[inline(never)]
pub fn verify(set: Set, public: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) -> bool {
    mldsa::listed::filled(set, public) && mldsa::verify(set, public, ctx, message, sig)
}

/// Verify under the key of a group, as each verifier of the standard runs it.
#[inline(never)]
pub fn verify_stock(key: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) -> bool {
    mldsa::verify(crate::suite::SET, key, ctx, message, sig)
}
