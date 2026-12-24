//! Signing (Fig. 8.2).

use crate::challenge::LastHash;
use crate::hash::{self, Digest, Iv};
use crate::signature::Signature;
use crate::vole::{self, Commitment};
use crate::{SecretKey, Variant, owf, quicksilver};
use std::hint::black_box;
use tf_core::{Gf128, ct, guard::guarded_deep, prg::os_random, shake::Shake128};

/// The values that a signer derives from its key and the message.
pub struct Coins {
    /// The root `r` of the tree.
    pub root: Gf128,
    /// The preimage of the IV.
    pub iv_pre: Iv,
}

impl SecretKey {
    /// Signs with fresh randomness.
    pub fn sign(&self, message: &[u8]) -> Vec<u8> {
        guarded_deep(|| self.sign_with_inner(message, &os_random()))
    }

    /// Signs with the randomness `rho`, which is zero for deterministic signing.
    ///
    /// Panics instead of returning a signature if it detects a hardware fault.
    pub fn sign_with(&self, message: &[u8], rho: &[u8; 16]) -> Vec<u8> {
        guarded_deep(|| self.sign_with_inner(message, rho))
    }

    fn sign_with_inner(&self, message: &[u8], rho: &[u8; 16]) -> Vec<u8> {
        let mu = self.public_key().mu(message);
        // The barrier keeps the digest in one place, for signing and the final check alike.
        let mu = black_box(&mu);
        let randomness = Randomness::derive(self, mu, rho);
        let signature = self.sign_with_coins_inner(mu, &randomness.coins(mu));
        self.release(signature, &randomness, mu).expect("a fault occurred during signing")
    }

    /// Signs the digest `mu` with the given coins, as a reference for threshold signers.
    ///
    /// Coins that are predictable or used twice can reveal the key.
    pub fn sign_with_coins(&self, mu: &Digest, coins: Coins) -> Vec<u8> {
        guarded_deep(|| self.sign_with_coins_inner(mu, &coins))
    }

    fn sign_with_coins_inner(&self, mu: &Digest, &Coins { root, iv_pre }: &Coins) -> Vec<u8> {
        let key = self.public_key();
        let params = &key.scheme.params;
        let label = key.label_for(mu);
        let iv = hash::iv(&iv_pre, &label);

        let u_hi = vole::derive_u_hi(params, root, &iv);
        let Commitment { tree, c, c_mult, correlation } = vole::commit(params, root, &u_hi, &iv);
        let com = hash::commitment(params, &tree.leaf_commitments);
        let chall1 = hash::chall1(&label, &com, &c, &c_mult, &iv_pre);

        let check = correlation.hash(&chall1);
        let witness = owf::extend_witness(params, self.secret(), &key.x);
        let coefficients = quicksilver::coefficients(key, &witness, &correlation.v);
        let d = witness ^ &correlation.u;
        let chall2 = hash::chall2(&chall1, &check, &d);

        let a = quicksilver::respond(&chall2, &coefficients, &correlation);
        let found = LastHash::new(key.scheme.variant, &chall2, &a, mu).grind(params);
        let (ctr, chall3) = found.expect("fails with probability below 2^-128");

        let a = [a[1], a[2], a[3], a[4], a[5], a[6]];
        Signature { c, c_mult, u_tilde: check.u, d, a, opening: tree.open(chall3), chall3, iv_pre, ctr }
            .to_bytes(key, mu)
    }

    /// Returns `signature` only if its `iv_pre` is `H_7(s || mu)`, computed a second time, where `s` is the
    /// last 32 bytes of the output of `H_3`.
    ///
    /// A fault that reuses an old tree or changes `mu` midway gives a valid signature that reveals
    /// the key. In v3 the verifier itself ties the tree to the message, and there is no `H_7`.
    fn release(&self, mut signature: Vec<u8>, randomness: &Randomness, mu: &Digest) -> Option<Vec<u8>> {
        let key = self.public_key();
        if key.scheme.variant == Variant::V3 {
            return Some(signature);
        }
        // Without the barriers, the compiler could reuse the first result.
        let expected = black_box(randomness).iv_pre(black_box(mu));
        if let Some(fields) = Signature::parse(key, mu, &signature)
            && fields.iv_pre == expected
        {
            return Some(signature);
        }
        ct::wipe(&mut signature);
        None
    }
}

/// The output of `H_3`.
struct Randomness {
    variant: Variant,
    bytes: [u8; 48],
}

impl Randomness {
    fn derive(key: &SecretKey, mu: &Digest, rho: &[u8; 16]) -> Self {
        let scheme = key.public_key().scheme;
        let variant = scheme.variant;
        let mut sponge = Shake128::new();
        if variant == Variant::Prime {
            sponge.absorb(&scheme.id());
        }
        sponge.absorb(key.secret()).absorb(mu).absorb(rho);
        Self { variant, bytes: hash::finish(&mut sponge, hash::RANDOMNESS) }
    }

    fn iv_pre(&self, mu: &Digest) -> Iv {
        if self.variant == Variant::V3 {
            return hash::array(&self.bytes, 16);
        }
        hash::finish(Shake128::new().absorb(&self.bytes[16..]).absorb(mu), hash::IV_PRE)
    }

    fn coins(&self, mu: &Digest) -> Coins {
        Coins { root: Gf128::from_bytes(hash::array(&self.bytes, 0)), iv_pre: self.iv_pre(mu) }
    }
}

impl Drop for Randomness {
    fn drop(&mut self) {
        ct::wipe(&mut self.bytes);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Scheme;

    #[test]
    fn a_tree_made_for_another_message_is_not_released() {
        for scheme in Scheme::all().filter(|scheme| scheme.variant != Variant::V3) {
            let key = SecretKey::generate(scheme);
            let [old_mu, mu] = [b"old", b"new"].map(|message| key.public_key().mu(message));
            let [old, fresh] = [&old_mu, &mu].map(|mu| Randomness::derive(&key, mu, &[0; 16]));
            let faulty = key.sign_with_coins(&mu, old.coins(&old_mu));
            assert!(key.public_key().verify(b"new", &faulty), "verifying alone would not notice");
            assert_eq!(key.release(faulty.clone(), &fresh, &mu), None, "the coins were stale");
            assert_eq!(key.release(faulty, &old, &mu), None, "mu changed after H_7");
        }
    }

    #[test]
    fn randomness_is_wiped() {
        let mut randomness = std::mem::ManuallyDrop::new(Randomness { variant: Variant::V3, bytes: [1; 48] });
        // SAFETY: the value is dropped once and owns nothing, so its fields stay valid.
        unsafe { std::mem::ManuallyDrop::drop(&mut randomness) };
        assert_eq!(randomness.bytes, [0; 48]);
    }
}
