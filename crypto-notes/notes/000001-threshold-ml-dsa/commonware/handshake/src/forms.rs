//! The two forms of an ML-DSA identity, on bytes: a peer is named by its whole key, or by a digest of it.

use crate::{Identity, hash, steps::join};
use alloc::{boxed::Box, vec, vec::Vec};
use core::hint::black_box;
use mldsa::listed::filled;
use mldsa::{PublicKey, Set, SigningKey};
use zeroize::Zeroize;

/// The length of the namespace in groups of seven bits, the namespace, and the message. Commonware
/// frames what it signs in this way.
pub fn frame(namespace: &[u8], message: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut rest = namespace.len();
    while rest >= 128 {
        out.push((rest % 128 + 128) as u8);
        rest /= 128;
    }
    out.push(rest as u8);
    out.extend_from_slice(namespace);
    out.extend_from_slice(message);
    out
}

/// The first of two signatures, if both are equal and valid. A refused one is wiped.
pub fn agreed(mut first: Vec<u8>, second: &[u8], valid: bool) -> Option<Vec<u8>> {
    if valid && first[..] == *second {
        return Some(first);
    }
    first.zeroize();
    None
}

/// The check of a signature that has not left. Its frames hold the signature in other forms, so they are wiped.
fn passes(public: &PublicKey, framed: &[u8], signature: &[u8]) -> bool {
    ct::wiped!(64 * 1024, { public.verify(&[], framed, signature) })
}

/// Deterministic ML-DSA.Sign under the empty context. A faulty signature beside a sound one on the
/// same message can show the key, even if it verifies. So this signs twice, compares and verifies.
/// A signature can be a secret, as the one behind a hedge is, so a call that returns leaves no other copy.
pub fn sign(key: &SigningKey, public: &PublicKey, namespace: &[u8], message: &[u8]) -> Option<Vec<u8>> {
    let framed = frame(namespace, message);
    let mut first = vec![0; public.set.sig_len()];
    let mut second = vec![0; public.set.sig_len()];
    let made = key.sign(&[], &framed, &[0; 32], &mut first);
    let again = key.sign(&[], &framed, &black_box([0; 32]), &mut second);
    let valid = passes(public, &framed, &first);
    let signature = agreed(first, &second, made & again & valid);
    second.zeroize();
    signature
}

/// A peer's key, expanded. None for a blank key, under which anyone signs.
pub fn expand(set: Set, key: &[u8]) -> Option<PublicKey> {
    if filled(set, key) { PublicKey::expand(set, key) } else { None }
}

/// The check of the whole-key form.
pub fn verify(public: &PublicKey, namespace: &[u8], message: &[u8], signature: &[u8]) -> bool {
    public.verify(&[], &frame(namespace, message), signature)
}

/// The check of the digest form, on a key followed by its signature. The name is tested first, so
/// that a foreign key is never expanded.
pub fn verify_named(set: Set, name: &[u8], namespace: &[u8], message: &[u8], carried: &[u8]) -> bool {
    let len = set.pk_len();
    if carried.len() < len {
        return false;
    }
    let key = &carried[..len];
    hash::name(key)[..] == *name
        && filled(set, key)
        && mldsa::verify(set, key, &[], &frame(namespace, message), &carried[len..])
}

/// An ML-DSA identity in either form. Its keys lie on the heap, so that a move leaves no copy of them.
pub struct Stock {
    digest: bool,
    key: Box<SigningKey>,
    expanded: Box<PublicKey>,
    public: Vec<u8>,
}

impl Stock {
    /// The identity of a seed, in the digest form or the whole-key form. None if a loop of FIPS 204
    /// passes its bound.
    pub fn new(set: Set, seed: &[u8; 32], digest: bool) -> Option<Stock> {
        ct::wiped!(if cfg!(debug_assertions) { 1152 << 10 } else { 640 << 10 }, {
            let mut public = vec![0; set.pk_len()];
            let mut secret = vec![0; set.sk_len()];
            let made = mldsa::keygen(set, seed, &mut public, &mut secret);
            let key = SigningKey::expand(set, &secret);
            secret.zeroize();
            match (key, PublicKey::expand(set, &public)) {
                (Some(key), Some(expanded)) if made => {
                    Some(Stock { digest, key: Box::new(key), expanded: Box::new(expanded), public })
                }
                _ => None,
            }
        })
    }
}

impl Identity for Stock {
    fn name(&self) -> Vec<u8> {
        if self.digest { hash::name(&self.public).to_vec() } else { self.public.clone() }
    }

    fn signature_len(&self) -> usize {
        let set = self.expanded.set;
        if self.digest { set.pk_len() + set.sig_len() } else { set.sig_len() }
    }

    /// Panics on a fault, and sets no mark.
    fn sign(&self, namespace: &[u8], message: &[u8]) -> Vec<u8> {
        let mut signature = sign(&self.key, &self.expanded, namespace, message).unwrap();
        if !self.digest {
            return signature;
        }
        let carried = join(&self.public, &signature);
        signature.zeroize();
        carried
    }

    fn verify(&self, name: &[u8], namespace: &[u8], message: &[u8], signature: &[u8]) -> bool {
        let set = self.expanded.set;
        if self.digest {
            verify_named(set, name, namespace, message, signature)
        } else {
            filled(set, name) && mldsa::verify(set, name, &[], &frame(namespace, message), signature)
        }
    }
}
