//! The signature slot, as the device and the host use it.
use base::Dg;
pub use values::signature::Signature;
use values::*;

/// What fixes a member's keys: the seed, the account's path and tv.
pub struct Root<'a> { pub suite: Suite, pub seed: &'a Dg, pub path: &'a [u8], pub tv: &'a Dg }
impl Root<'_> {
    pub fn key(&self, tag: &str) -> Dg { digest(&self.suite.seeded(self.seed, tag, &[self.path, &bytes(self.tv)], 32)) }
}
/// What the signing randomness hashes besides the keys and the message.
pub struct Session { pub set: u64, pub firmware: Dg, pub request: Dg, pub draw: Dg }

pub trait Scheme: Send + Sync {
    /// The key digest.
    fn kd(&self, k: &Root) -> Dg;
    /// One run from the seed. The reply is what the device releases for one ref.
    fn sign(&self, k: &Root, msg: &Dg, s: &Session) -> Option<Signature>;
    /// The signature check, outside the circuit.
    fn verify(&self, kd: &Dg, msg: &Dg, reply: &[u64]) -> bool;
}

/// The preimage-proof signature and its stand-ins. Set 1 is the one parameter set.
impl Scheme for signature::Scheme {
    fn kd(&self, k: &Root) -> Dg { self.key_digest(&k.key("ask")) }
    fn sign(&self, k: &Root, msg: &Dg, s: &Session) -> Option<Signature> {
        let session = signature::Session { firmware: s.firmware, request: s.request, draw: s.draw };
        let x = self.run(k.suite, &self.key(k.suite, k.seed, k.path, k.tv), msg, &session, Default::default());
        (s.set == 1 && !x.is_empty()).then_some(x)
    }
    fn verify(&self, kd: &Dg, msg: &Dg, reply: &[u64]) -> bool { signature::Scheme::verify(*self, kd, msg, reply) }
}

/// ML-DSA-87. The reply is the public key and the signature, 7,219 bytes, in words.
pub struct MlDsa;
const RING: mldsa::Ring = mldsa::Ring::Product;
pub const VK: usize = 2592;
pub const REPLY: usize = VK + 4627;
impl MlDsa {
    fn keys(k: &Root) -> mldsa::device::Keys { mldsa::device::Keys::new(RING, k.seed, k.path, k.tv) }
    fn bytes(reply: &[u64]) -> Vec<u8> { let mut b = bytes(reply); b.resize(REPLY, 0); b }
    /// The words of a check; for a reply that Verify refuses, whatever words can be computed.
    pub fn witness(reply: &[u64], msg: &Dg) -> mldsa::Witness {
        let b = MlDsa::bytes(reply);
        RING.witness(&b[..VK], msg, &b[VK..]).or_else(|| RING.forced(&b[..VK], msg, &b[VK..])).unwrap_or_default()
    }
}
impl Scheme for MlDsa {
    fn kd(&self, k: &Root) -> Dg { MlDsa::keys(k).kd }
    fn sign(&self, k: &Root, msg: &Dg, s: &Session) -> Option<Signature> {
        let k = MlDsa::keys(k);
        Some(words(&[&k.vk[..], &k.sign(&s.firmware, msg, &s.draw)?].concat()))
    }
    fn verify(&self, kd: &Dg, msg: &Dg, reply: &[u64]) -> bool {
        let b = MlDsa::bytes(reply);
        RING.key_digest(&b[..VK]) == *kd && RING.witness(&b[..VK], msg, &b[VK..]).is_some()
    }
}
