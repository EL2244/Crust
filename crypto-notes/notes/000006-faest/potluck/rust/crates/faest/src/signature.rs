//! The encoding of signatures.

use crate::challenge::Chall3;
use crate::hash::{Digest, Iv, array, decode, encode};
use crate::params::{DEGREE, N_MASK, N_MULT};
use crate::tree::Opening;
use crate::{PublicKey, Variant};
use tf_core::{BitMatrix, Gf128};

/// The fields of a signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    /// The VOLE corrections, `tau - 1` by `ell`.
    pub c: BitMatrix,
    /// The gate corrections, `N_MASK` by `N_MULT`.
    pub c_mult: BitMatrix,
    /// The hash of `u`.
    pub u_tilde: [Gf128; 4],
    /// The masked witness, 1 by `ell`.
    pub d: BitMatrix,
    /// The proof coefficients `a_1` to `a_6`, before FAEST′ adds `mu` to the first two.
    pub a: [Gf128; DEGREE - 1],
    /// The opening of the tree.
    pub opening: Opening,
    /// The last challenge.
    pub chall3: Chall3,
    /// The preimage of the IV.
    pub iv_pre: Iv,
    /// The grinding counter.
    pub ctr: u32,
}

impl Signature {
    /// The encoding, as a signature under `key` on the message with digest `mu`.
    ///
    /// Panics if the opening does not fit.
    pub fn to_bytes(&self, key: &PublicKey, mu: &Digest) -> Vec<u8> {
        let (params, variant) = (&key.scheme.params, key.scheme.variant);
        let a = toggle_mask(variant, self.a, mu);
        let mut padded = vec![0; 16 * params.t_open];
        padded[..16 * self.opening.nodes.len()].copy_from_slice(&encode(&self.opening.nodes));
        let mut bytes = Vec::with_capacity(params.signature_bytes());
        bytes.extend_from_slice(&self.c.to_bytes());
        bytes.extend_from_slice(&self.c_mult.to_bytes());
        bytes.extend_from_slice(&encode(&self.u_tilde));
        bytes.extend_from_slice(&self.d.to_bytes());
        bytes.extend_from_slice(&encode(&a));
        bytes.extend_from_slice(&self.opening.hidden_commitments);
        bytes.extend_from_slice(&padded);
        bytes.extend_from_slice(&self.chall3.to_bytes());
        bytes.extend_from_slice(&self.iv_pre);
        bytes.extend_from_slice(&self.ctr.to_le_bytes());
        bytes
    }

    /// The inverse of [`to_bytes`](Self::to_bytes). Accepts only canonical encodings, whose opening
    /// has the length that the challenge determines.
    #[allow(clippy::question_mark, reason = "the form that lean/ties translates")]
    pub fn parse(key: &PublicKey, mu: &Digest, bytes: &[u8]) -> Option<Self> {
        let params = &key.scheme.params;
        if bytes.len() != params.signature_bytes() {
            return None;
        }
        let (c, rest) = bytes.split_at((params.tau - 1) * params.ell / 8);
        let (c_mult, rest) = rest.split_at(N_MASK * N_MULT / 8);
        let (u_tilde, rest) = rest.split_at(16 * 4);
        let (d, rest) = rest.split_at(params.ell / 8);
        let (a, rest) = rest.split_at(16 * (DEGREE - 1));
        let (hidden_commitments, rest) = rest.split_at(params.tau * params.leaf_commitment_bytes());
        let (padded, rest) = rest.split_at(16 * params.t_open);

        let Some(chall3) = Chall3::from_bytes(params, array(rest, 0)) else { return None };
        let Some(nodes) = unpad(padded, chall3.revealed_nodes().len()) else { return None };
        Some(Self {
            c: BitMatrix::from_bytes(params.tau - 1, params.ell, c),
            c_mult: BitMatrix::from_bytes(N_MASK, N_MULT, c_mult),
            u_tilde: decode(u_tilde),
            d: BitMatrix::from_bytes(1, params.ell, d),
            a: toggle_mask(key.scheme.variant, decode(a), mu),
            opening: Opening { hidden_commitments: hidden_commitments.to_vec(), nodes },
            chall3,
            iv_pre: array(rest, 16),
            ctr: u32::from_le_bytes(array(rest, 32)),
        })
    }
}

/// The first `count` nodes of `padded`, if it has as many and the rest is zero.
fn unpad(padded: &[u8], count: usize) -> Option<Vec<Gf128>> {
    if padded.len() / 16 < count {
        return None;
    }
    let mut excess = 0;
    for i in 16 * count..padded.len() {
        excess |= padded[i];
    }
    if excess != 0 {
        return None;
    }
    let mut nodes = Vec::with_capacity(count);
    for i in 0..count {
        nodes.push(Gf128::from_bytes(array(padded, 16 * i)));
    }
    Some(nodes)
}

/// FAEST′ sends `(a_1 || a_2) ^ mu`, so that one signature cannot be valid for two messages.
fn toggle_mask(variant: Variant, mut a: [Gf128; DEGREE - 1], mu: &Digest) -> [Gf128; DEGREE - 1] {
    if variant == Variant::Prime {
        let mask = decode::<2>(mu);
        a[0] ^= mask[0];
        a[1] ^= mask[1];
    }
    a
}
