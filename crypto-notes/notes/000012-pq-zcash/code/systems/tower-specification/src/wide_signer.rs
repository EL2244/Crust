//! The wide signer (24-byte values, 29,436-byte signatures) behind the interface of the narrow one.
use crate::word::W;

#[allow(dead_code)]
#[path = "../../../shared/recursive-proof/ledger/src/signer.rs"]
mod wide;
pub use wide::{Key as WideKey, SIG_BYTES};

/// Limbs in the variables of one signature check.
pub const CIRCUIT_VARS: usize = 12790;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Signature(pub Vec<u64>);

#[derive(Clone)]
pub struct Scheme(wide::Set);

pub struct Key {
    key: WideKey,
    pub vk: W,
}

impl Scheme {
    pub fn new(chain_id: &W) -> Self {
        Scheme(wide::Set::new(chain_id))
    }
    pub fn keygen(&self, seed: &W) -> Key {
        let key = self.0.keygen(seed);
        Key { vk: key.vk, key }
    }
    pub fn verify(&self, vk: &W, m: &W, s: &Signature) -> bool {
        self.0.verify(vk, m, &s.0)
    }
    pub fn fits_circuit(&self, vk: &W, m: &W, s: &Signature) -> bool {
        self.circuit_vars(vk, m, s).is_some()
    }
    pub fn circuit_vars(&self, vk: &W, m: &W, s: &Signature) -> Option<Vec<u64>> {
        self.0.circuit_vars(vk, m, &s.0)
    }
}

impl Key {
    pub fn sign(&self, m: &W) -> Option<Signature> {
        self.key.sign(m).map(Signature)
    }
}

impl Signature {
    pub fn to_bytes(&self) -> Vec<u8> {
        wide::to_bytes(&self.0)
    }
    pub fn from_bytes(b: &[u8]) -> Option<Signature> {
        wide::from_bytes(b).map(Signature)
    }
}
