//! Verification (Fig. 8.3).

use crate::challenge::LastHash;
use crate::params::DEGREE;
use crate::signature::Signature;
use crate::tree::Tree;
use crate::vole::{self, VoleHash};
use crate::{PublicKey, hash, quicksilver};

impl PublicKey {
    /// Whether `signature` is valid for `message`.
    #[must_use]
    pub fn verify(&self, message: &[u8], signature: &[u8]) -> bool {
        let params = &self.scheme.params;
        let mu = self.mu(message);
        let Some(signature) = Signature::parse(self, &mu, signature) else { return false };
        let Signature { c, c_mult, u_tilde, d, a, opening, chall3, iv_pre, ctr } = signature;
        let label = self.label_for(&mu);
        let iv = hash::iv(&iv_pre, &label);

        let tree = Tree::reconstruct(params, &opening, chall3, &iv);
        let keys = vole::reconstruct(params, &tree, chall3, &c, &c_mult, &iv);
        let com = hash::commitment(params, &tree.leaf_commitments);
        let chall1 = hash::chall1(&label, &com, &c, &c_mult, &iv_pre);

        let mut v_tilde = vole::vole_hash(&chall1, &keys.q, &keys.q_bar);
        for j in 0..4 {
            v_tilde[j] ^= u_tilde[j] * keys.delta;
        }
        let chall2 = hash::chall2(&chall1, &VoleHash { u: u_tilde, v: v_tilde }, &d);

        let mut proof = [quicksilver::expected_a0(self, &chall2, &keys, &d, &a); DEGREE];
        proof[1..].copy_from_slice(&a);
        LastHash::new(self.scheme.variant, &chall2, &proof, &mu).output(ctr) == chall3.to_bytes()
    }
}
