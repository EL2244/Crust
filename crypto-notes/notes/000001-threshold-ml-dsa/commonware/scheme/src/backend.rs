//! The implementation of ML-DSA-65 under the schemes.

use chain_core::{KEY, SIGNATURE};
use core::{fmt::Debug, sync::atomic::AtomicBool};
#[cfg(feature = "mocks")]
use ml_dsa::{
    EncodedSignature, EncodedVerifyingKey, Keypair as _, MlDsa65, Signature, SigningKey, VerifyingKey,
};
use mldsa::{listed::filled, params::Set};
use zeroize::Zeroizing;

/// ML-DSA-65 of FIPS 204, with deterministic signing and public keys that are expanded once. A signature may be
/// withheld after it is made and checked, so a backend keeps it on the stack, where the caller wipes it.
pub trait Backend: Clone + Debug + Send + Sync + 'static {
    /// A signing key. It is cleared when it is dropped, as a best effort.
    type Secret: Send + Sync;
    /// A public key with its matrix expanded.
    type Public: Send + Sync;

    /// `KeyGen_internal` on `seed`.
    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]);

    /// Decodes a public key and expands its matrix. It takes any bytes, since members choose their keys.
    /// Under a blank key, for which anyone signs, nothing verifies, as in `chain_core::ext::verify`.
    fn expand(key: &[u8; KEY]) -> Self::Public;

    /// The deterministic variant of `Sign`, with the empty context string. If no attempt passes, it gives zeros,
    /// which no key accepts.
    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE];

    /// `Verify` with the empty context string. It is false on a signature of a wrong length.
    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool;

    /// The mark that signing has met a fault in this process. All vote keys and all backends share it.
    /// A test that injects faults gives its backend a mark of its own.
    fn faulted() -> &'static AtomicBool {
        static MARK: AtomicBool = AtomicBool::new(false);
        &MARK
    }
}

/// Bytes of stack that a call on a secret overwrites when it ends.
pub(crate) const DEPTH: usize = 256 * 1024;

/// The crate `ml-dsa` of RustCrypto, for tests and measurements. The wiping of withheld signatures is not claimed
/// for it.
#[cfg(feature = "mocks")]
#[derive(Clone, Debug)]
pub struct RustCrypto;

#[cfg(feature = "mocks")]
impl Backend for RustCrypto {
    type Secret = Box<SigningKey<MlDsa65>>;
    type Public = Option<VerifyingKey<MlDsa65>>;

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        ct::wiped!(2 * DEPTH, {
            // The library forms the key and its matrix on the stack.
            let secret = Box::new(SigningKey::<MlDsa65>::from_seed(seed.into()));
            let mut public = [0u8; KEY];
            public.copy_from_slice(&secret.verifying_key().encode());
            (secret, public)
        })
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        let encoded =
            EncodedVerifyingKey::<MlDsa65>::try_from(&key[..]).expect("the length is that of a key");
        filled(Set::MlDsa65, key).then(|| VerifyingKey::decode(&encoded))
    }

    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        ct::wiped!(DEPTH, {
            let signature = secret.expanded_key().sign_deterministic(message, &[]);
            let mut out = [0u8; SIGNATURE];
            if let Ok(signature) = signature {
                out.copy_from_slice(&signature.encode());
            }
            out
        })
    }

    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        let Ok(encoded) = EncodedSignature::<MlDsa65>::try_from(signature) else {
            return false;
        };
        let Some(signature) = Signature::<MlDsa65>::decode(&encoded) else {
            return false;
        };
        public.as_ref().is_some_and(|key| key.verify_with_context(message, &[], &signature))
    }
}

/// The crate `mldsa` of this repository, in portable code. It is the default.
#[derive(Clone, Debug)]
pub struct Plain;

impl Backend for Plain {
    type Secret = Box<mldsa::sign::SigningKey>;
    type Public = Option<Box<mldsa::verify::PublicKey>>;

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        ct::wiped!(DEPTH, {
            let mut public = [0u8; KEY];
            let mut secret = Zeroizing::new(vec![0u8; Set::MlDsa65.sk_len()]);
            assert!(
                mldsa::sign::keygen(Set::MlDsa65, seed, &mut public, &mut secret),
                "the seed gives a key"
            );
            let expanded = mldsa::sign::SigningKey::expand(Set::MlDsa65, &secret);
            (Box::new(expanded.expect("the length is that of a key")), public)
        })
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        filled(Set::MlDsa65, key).then_some(())?;
        mldsa::verify::PublicKey::expand(Set::MlDsa65, key).map(Box::new)
    }

    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        ct::wiped!(DEPTH, {
            let mut out = [0u8; SIGNATURE];
            if !secret.sign(&[], message, &[0u8; 32], &mut out) {
                out.fill(0);
            }
            out
        })
    }

    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        public.as_ref().is_some_and(|key| key.verify(&[], message, signature))
    }
}

/// Checks by the crate `aws-lc-rs`, which has vector code for common processors and expands the
/// matrix at each check. It has no deterministic signing, so the crate `mldsa` signs.
#[cfg(feature = "aws-lc")]
#[derive(Clone, Debug)]
pub struct AwsLc;

#[cfg(feature = "aws-lc")]
impl Backend for AwsLc {
    type Secret = <Plain as Backend>::Secret;
    type Public = Option<aws_lc_rs::signature::ParsedPublicKey>;

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        Plain::generate(seed)
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        // The key goes in its standard DER wrapping.
        const HEAD: [u8; 22] = [
            0x30, 0x82, 0x07, 0xb2, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03,
            0x12, 0x03, 0x82, 0x07, 0xa1, 0x00,
        ];
        filled(Set::MlDsa65, key).then_some(())?;
        let info = [&HEAD[..], key].concat();
        aws_lc_rs::signature::ParsedPublicKey::new(&aws_lc_rs::signature::ML_DSA_65, info).ok()
    }

    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        Plain::sign(secret, message)
    }

    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        public.as_ref().is_some_and(|key| key.verify_sig(message, signature).is_ok())
    }
}
