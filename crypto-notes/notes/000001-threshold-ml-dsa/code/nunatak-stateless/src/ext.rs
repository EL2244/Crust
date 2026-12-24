//! Calls into outside crates, on bytes, for key generation: ML-KEM-1024 (FIPS 203) through the crate kem, for the
//! items that carry contributions, and ML-DSA-65 identity keys, with which parties sign what they send.
use crate::code::same;
use core::hint::black_box;
use mldsa::Set;
use zeroize::{Zeroize, Zeroizing};

/// Bytes of an encapsulation key of ML-KEM-1024.
pub const EK_LEN: usize = 1568;
/// Bytes of a ciphertext of ML-KEM-1024.
pub const CT_LEN: usize = 1568;
/// Bytes of an identity public key (ML-DSA-65).
pub const ID_PK_LEN: usize = 1952;
/// Bytes of an identity secret, the seed of an ML-DSA-65 key.
pub const ID_SECRET_LEN: usize = 32;
/// Bytes of an identity signature (ML-DSA-65).
pub const ID_SIG_LEN: usize = 3309;

/// Bytes of an encoded secret key of ML-DSA-65.
const ID_SK_LEN: usize = 4032;
/// Bytes of stack that are overwritten after a call on an identity secret.
const STACK: usize = 1 << 18;

const KEM: kem::Set = kem::Set::MlKem1024;
/// The context string of every identity signature, so that these signatures mean nothing elsewhere.
const CONTEXT: &[u8] = b"nunatak-stateless/keygen";

/// The encapsulation key of the decapsulation key that the seed (d, then z) gives.
pub fn kem_public(seed: &[u8; 64]) -> Vec<u8> {
    kem::public_key(KEM, seed)
}

/// Whether ek passes the check of FIPS 203, section 7.2 (its length, and each coefficient below q) and is not blank.
pub fn kem_valid(ek: &[u8]) -> bool {
    kem::valid_key(KEM, ek)
}

/// A ciphertext and the shared key, or None if ek fails the checks of FIPS 203, section 7.2, or is blank.
pub fn encapsulate(ek: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, [u8; 32])> {
    match kem::encapsulate(KEM, ek, coins) {
        Some((ciphertext, secret)) => Some((ciphertext, *secret)),
        None => None,
    }
}

/// The shared key of a ciphertext under the seed's key, or None for a ciphertext of another length.
pub fn decapsulate(seed: &[u8; 64], ciphertext: &[u8]) -> Option<[u8; 32]> {
    match kem::decapsulate(KEM, seed, ciphertext) {
        Some(secret) => Some(*secret),
        None => None,
    }
}

/// The public key and the encoded secret key that an identity secret gives (ML-DSA.KeyGen_internal), or None for
/// another length. A secret that changed in store gives another key, so no nonce serves two signatures.
fn expand(secret: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    if secret.len() != ID_SECRET_LEN {
        return None;
    }
    let mut seed = [0; ID_SECRET_LEN];
    seed.copy_from_slice(secret);
    let mut pk = vec![0; ID_PK_LEN];
    let mut sk = vec![0; ID_SK_LEN];
    let made = mldsa::keygen(Set::MlDsa65, &seed, &mut pk, &mut sk);
    seed.zeroize();
    if !made {
        sk.zeroize();
        return None;
    }
    ct::open_slice(&pk);
    #[cfg(test)]
    tests::fault(&mut sk);
    Some((pk, sk))
}

/// The public key of a secret, or None.
fn public_of(secret: &[u8]) -> Option<Vec<u8>> {
    match expand(secret) {
        Some((pk, mut sk)) => {
            sk.zeroize();
            Some(pk)
        }
        None => None,
    }
}

/// An identity from a seed: the public key, and the secret, a copy of the seed that is wiped when it drops.
pub fn identity(seed: &[u8; 32]) -> (Vec<u8>, Zeroizing<Vec<u8>>) {
    ct::wiped!(STACK, {
        match public_of(seed) {
            Some(pk) => (pk, Zeroizing::new(seed.to_vec())),
            None => (Vec::new(), Zeroizing::new(Vec::new())),
        }
    })
}

/// The hash of a public key, tr of FIPS 204, by which a party knows that its secret is the one that the purpose
/// names.
pub fn identity_hash(pk: &[u8]) -> [u8; 64] {
    mldsa::hash::tr(pk)
}

/// The hash tr of the public key that a secret gives, or None.
pub fn secret_hash(secret: &[u8]) -> Option<[u8; 64]> {
    ct::wiped!(STACK, {
        match public_of(secret) {
            Some(pk) => Some(identity_hash(&pk)),
            None => None,
        }
    })
}

/// A deterministic signature on a digest of 64 bytes. It is made twice, each time from the secret on, and it is None
/// unless both agree and verify under key, the public key of the signer. So one fault in a run, or a secret that has
/// changed in memory, lets no false signature out.
pub fn sign(secret: &[u8], key: &[u8], digest: &[u8; 64]) -> Option<Vec<u8>> {
    ct::wiped!(STACK, {
        let mut first = sign_once(secret, digest);
        // black_box keeps the compiler from taking the first result for the second.
        let mut second = sign_once(black_box(secret), digest);
        let agree = same(&first, &second);
        second.zeroize();
        if agree && ct::open(verify(key, digest, &first)) {
            Some(first)
        } else {
            // A false signature can show the key, alone or beside a true one.
            first.zeroize();
            None
        }
    })
}

/// The signature under the key that the secret gives, or no bytes.
fn sign_once(secret: &[u8], digest: &[u8; 64]) -> Vec<u8> {
    match expand(secret) {
        Some((_, mut sk)) => {
            let mut sig = vec![0; ID_SIG_LEN];
            let made = mldsa::sign(Set::MlDsa65, &sk, CONTEXT, digest, &[0; 32], &mut sig);
            sk.zeroize();
            if made {
                sig
            } else {
                sig.zeroize();
                Vec::new()
            }
        }
        None => Vec::new(),
    }
}

/// Whether a signature on a digest verifies under a public key.
pub fn verify(pk: &[u8], digest: &[u8; 64], sig: &[u8]) -> bool {
    sig.len() == ID_SIG_LEN && mldsa::verify(Set::MlDsa65, pk, CONTEXT, digest, sig)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    thread_local! {
        /// The keys still to make before the faults, the number of keys that they then hit, and the bytes that they
        /// set to zero.
        static FAULT: Cell<(usize, usize, usize, usize)> = const { Cell::new((0, 0, 0, 0)) };
    }

    /// A fault between the expansion of the secret and the signature.
    pub(super) fn fault(sk: &mut [u8]) {
        match FAULT.get() {
            (0, 0, ..) => {}
            (0, hits, from, to) => {
                sk[from..to].fill(0);
                FAULT.set((0, hits - 1, from, to));
            }
            (wait, hits, from, to) => FAULT.set((wait - 1, hits, from, to)),
        }
    }

    /// The signature of the seed of ones under these faults, and the number of faults that hit nothing.
    fn signed(wait: usize, hits: usize, from: usize, to: usize) -> (Option<Vec<u8>>, usize) {
        let (pk, secret) = identity(&[1; 32]);
        FAULT.set((wait, hits, from, to));
        let sig = sign(&secret, &pk, &[2; 64]);
        (sig, FAULT.replace((0, 0, 0, 0)).1)
    }

    #[test]
    fn one_fault_in_a_key_lets_no_false_signature_out() {
        let (sig, left) = signed(2, 1, 32, 64);
        assert!(
            sig.is_some() && left == 1,
            "the control: a signature makes two keys, so this fault is too late"
        );
        for wait in 0..2 {
            // rho, the seed K for nonces, tr, s1 and t0
            for (from, to) in [(0, 32), (32, 64), (64, 128), (128, 160), (2000, 2400)] {
                assert!(signed(wait, 1, from, to) == (None, 0), "bytes {from} to {to} of key {wait}");
            }
            // A small change of s2 can leave the signature as it is.
            assert!(signed(wait, 1, 800, 832) == (sig.clone(), 0), "s2 of key {wait}");
        }
    }

    /// The limit of computing twice: the same fault on K in both runs passes, since the signature is valid.
    #[test]
    fn two_equal_faults_pass_only_if_the_signature_verifies() {
        let (sig, _) = signed(0, 2, 32, 64);
        assert!(sig.is_some() && sig != signed(0, 0, 0, 0).0);
        for (from, to) in [(0, 32), (64, 128), (128, 160)] {
            assert!(signed(0, 2, from, to) == (None, 0), "bytes {from} to {to}");
        }
    }
}
