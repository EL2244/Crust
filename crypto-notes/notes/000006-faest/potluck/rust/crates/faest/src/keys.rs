//! Keys (Fig. 8.1).

use crate::hash::{self, Digest};
use crate::{Scheme, Variant, owf};
use tf_core::{ct, guard::guarded, prg::os_random, shake::Shake128};

/// An input and output of the one-way function, and the scheme they are used with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicKey {
    /// The scheme; it is not part of the encoding.
    pub scheme: Scheme,
    /// The public input.
    pub x: [u8; 16],
    /// The output.
    pub y: [u8; 16],
}

tf_core::spare!(PublicKey { scheme, x, y });

impl PublicKey {
    /// Reads `x || y`.
    pub fn from_bytes(scheme: Scheme, bytes: &[u8; 32]) -> Self {
        Self { scheme, x: hash::array(bytes, 0), y: hash::array(bytes, 16) }
    }

    /// The encoding `x || y`.
    pub fn to_bytes(&self) -> [u8; 32] {
        let mut bytes = [0; 32];
        bytes[..16].copy_from_slice(&self.x);
        bytes[16..].copy_from_slice(&self.y);
        bytes
    }

    /// The message digest `mu`.
    pub fn mu(&self, message: &[u8]) -> Digest {
        hash::finish(Shake128::new().absorb(&self.to_bytes()).absorb(message), hash::MESSAGE)
    }

    /// The label `lbl`, which replaces v3's `mu` in the IV and the first challenge.
    pub fn label(&self) -> Digest {
        hash::finish(Shake128::new().absorb(&self.scheme.id()).absorb(&self.to_bytes()), hash::LABEL)
    }

    /// What the IV and the first challenge of a signature on `mu` are bound to.
    pub fn label_for(&self, mu: &Digest) -> Digest {
        if self.scheme.variant == Variant::V3 { *mu } else { self.label() }
    }
}

/// A signing key.
#[derive(Clone)]
pub struct SecretKey {
    k: Box<[u8; 16]>,
    public: PublicKey,
}

tf_core::spare!(SecretKey { k, public });

impl SecretKey {
    /// A fresh key from the operating system's randomness.
    pub fn generate(scheme: Scheme) -> Self {
        guarded(|| Self::generate_inner(scheme))
    }

    fn generate_inner(scheme: Scheme) -> Self {
        loop {
            if let Some(key) = Self::new_inner(scheme, os_random(), os_random()) {
                return key;
            }
        }
    }

    /// The key with secret `k` and public input `x`, unless the two lowest bits of `k` are both set.
    pub fn new(scheme: Scheme, k: [u8; 16], x: [u8; 16]) -> Option<Self> {
        guarded(|| Self::new_inner(scheme, k, x))
    }

    fn new_inner(scheme: Scheme, k: [u8; 16], x: [u8; 16]) -> Option<Self> {
        if k[0] & 3 == 3 {
            return None;
        }
        Some(Self {
            k: Box::new(k),
            public: PublicKey { scheme, x, y: owf::evaluate(&scheme.params, &k, &x) },
        })
    }

    /// The secret `k`.
    pub fn secret(&self) -> &[u8; 16] {
        &self.k
    }

    /// The matching public key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        ct::wipe(&mut *self.k);
    }
}
