//! Keys (Algorithm 1), signing (Algorithm 3) and verification (Algorithm 4).

use crate::challenge::Challenge;
use crate::equations::{self, Vectors, dots, interleave};
use crate::field::embed_all;
use crate::hash::{self, Digest, Prefix};
use crate::line::{self, Line};
use crate::{HIDDEN, Hidden, KEY_BYTES, Params, Presignature, VARIABLES, blocks, tree};
use tf_core::{Gf128, ct, guard::guarded_deep, prg::os_random};

/// A public key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicKey {
    /// The parameter set.
    pub params: Params,
    /// The seed of the equations.
    pub seed: [u8; 32],
    /// The values of the equations at the secret solution.
    pub y: [u8; 32],
}

tf_core::spare!(PublicKey { params, seed, y });

/// A secret key.
#[derive(Clone)]
pub struct SecretKey {
    pub(crate) public: PublicKey,
    pub(crate) x: [u8; KEY_BYTES],
}

tf_core::spare!(SecretKey { public, x });

impl SecretKey {
    /// *Gen*, with coins from the operating system.
    pub fn generate(params: &Params) -> Self {
        guarded_deep(|| Self::new_inner(params, os_random(), os_random()))
    }

    /// *Gen* on given coins: the solution and the seed of the equations.
    pub fn new(params: &Params, x: [u8; KEY_BYTES], seed: [u8; 32]) -> Self {
        guarded_deep(|| Self::new_inner(params, x, seed))
    }

    fn new_inner(params: &Params, x: [u8; KEY_BYTES], seed: [u8; 32]) -> Self {
        let lifted = embed_all(&x);
        let vectors = Vectors::new(params.field, &lifted);
        let equations = equations::expand(params, &seed);
        let mut y = Vec::with_capacity(equations.len());
        for i in 0..equations.len() {
            y.push(
                params.field.dot(&vectors.times(&equations[i]), &lifted) ^ vectors.dot_b(&equations[i])[0],
            );
        }
        let y = blocks::array(&params.field.serialize(&y), 0);
        Self { public: PublicKey { params: *params, seed, y }, x }
    }

    /// The public key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// The solution.
    pub fn solution(&self) -> &[u8; KEY_BYTES] {
        &self.x
    }

    /// *Pre* on given coins: the left node at depth 1 of each tree, and the salt.
    pub fn presign(&self, roots: &[Gf128], salt: Gf128) -> Presignature {
        guarded_deep(|| self.presign_inner(roots, salt))
    }

    /// A signature with coins from the operating system.
    pub fn sign(&self, message: &[u8]) -> Vec<u8> {
        let coin = || Gf128::from_bytes(os_random());
        guarded_deep(|| self.sign_with_inner(coin(), coin(), message))
    }

    /// The signature of the specification for this master seed and salt.
    pub fn sign_with(&self, master: Gf128, salt: Gf128, message: &[u8]) -> Vec<u8> {
        guarded_deep(|| self.sign_with_inner(master, salt, message))
    }

    fn sign_with_inner(&self, master: Gf128, salt: Gf128, message: &[u8]) -> Vec<u8> {
        let roots = tree::roots(&self.public.params, salt, master);
        let presignature = self.presign_inner(&roots, salt);
        presignature.finish_inner(&hash::message(message)).expect("some counter is valid")
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        ct::wipe(&mut self.x);
    }
}

impl PublicKey {
    /// The parameter set.
    pub fn set(&self) -> &Params {
        &self.params
    }

    /// The length of the encoding.
    pub const BYTES: usize = 64;

    /// The encoding.
    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut bytes = [0; Self::BYTES];
        bytes[..32].copy_from_slice(&self.seed);
        bytes[32..].copy_from_slice(&self.y);
        bytes
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    pub fn from_bytes(params: &Params, bytes: &[u8; Self::BYTES]) -> Self {
        Self { params: *params, seed: blocks::array(bytes, 0), y: blocks::array(bytes, 32) }
    }

    /// Whether `signature` is valid for `message`.
    pub fn verify(&self, message: &[u8], signature: &[u8]) -> bool {
        let params = &self.params;
        if signature.len() != params.signature_bytes() {
            return false;
        }
        let id = blocks::array(signature, 0);
        let salt = Gf128::from_bytes(blocks::array(signature, 32));
        let nonce = u32::from_le_bytes(blocks::array(signature, 48));
        let Some(challenge) = Challenge::derive(params, id, nonce) else { return false };
        let mut opening = blocks::parse(&signature[52..]);

        let (mut leaves, mut corrections, mut alpha1) = (Vec::new(), Vec::new(), Vec::new());
        let (mut r, mut x, mut u) = (Vec::new(), Vec::new(), Vec::new());
        let (depth, size) = (params.depth, params.depth + 4);
        for e in 0..params.tau {
            let (hidden, chunk) = (challenge.hidden[e], &mut opening[e * size..(e + 1) * size]);
            let (x_value, u_value) = evaluate(params, salt, e, hidden, chunk, &mut leaves);
            corrections.push(chunk[depth + 2]);
            alpha1.push(chunk[depth + 3]);
            r.push(line::point(hidden));
            x.push(x_value);
            u.push(u_value);
        }
        let commitments = hash::commitments(params, salt, &leaves, &corrections);
        let answers = self.answers(&r, &x, &u, &commitments, &alpha1);
        let (public, last) = split_answers(&answers);
        Prefix::new(self, &commitments, public).signature_id(&last, &hash::message(message)) == id
    }

    /// `alpha_0` and `alpha_1` of each repetition, from the values of its lines at the point `r[e]`.
    fn answers(
        &self,
        r: &[u16],
        x: &[[u16; VARIABLES]],
        u: &[Gf128],
        commitments: &[Digest],
        alpha1: &[Gf128],
    ) -> Vec<Gf128> {
        let (params, field) = (&self.params, self.params.field);
        let x = interleave(x);
        let vectors = Vectors::new(field, &x);
        let (equations, y) = (equations::expand(params, &self.seed), field.parse(&self.y));
        let count = equations.len();
        let mut z = vec![0; params.tau * count];
        for i in 0..count {
            let (quadratic, linear) =
                (dots(field, &vectors.times(&equations[i]), &x), vectors.dot_b(&equations[i]));
            for e in 0..params.tau {
                z[e * count + i] = quadratic[e] ^ field.mul(r[e], linear[e] ^ field.mul(r[e], y[i]));
            }
        }
        let mut answers = Vec::with_capacity(2 * params.tau);
        for e in 0..params.tau {
            let matrix = hash::batching_matrix(params, &commitments[e]);
            let value = u[e] ^ line::batch(params, &matrix, &z[e * count..(e + 1) * count]);
            answers.extend_from_slice(&[value ^ line::scale(params, r[e], alpha1[e]), alpha1[e]]);
        }
        answers
    }
}

/// The values of the lines of tree `e` at the point of the hidden leaf. `chunk` is the tree's part of the
/// signature. The commitments of the leaves are appended to `leaves`.
fn evaluate(
    params: &Params,
    salt: Gf128,
    e: usize,
    hidden: usize,
    chunk: &mut [Gf128],
    leaves: &mut Vec<u8>,
) -> ([u16; VARIABLES], Gf128) {
    let depth = params.depth;
    let seeds = tree::expand_except(params, salt, e, hidden, &mut chunk[..depth], false);
    let (mut commitments, mut streams) = (tree::commit(salt, e, &seeds), tree::streams(salt, e, &seeds));
    commitments[hidden] = [chunk[depth], chunk[depth + 1]];
    streams[hidden] = [Gf128::ZERO; 3];
    blocks::append_pairs(leaves, &commitments);

    let (line, r) = (Line::new(params, &line::fold(params, &streams)), line::point(hidden));
    let slope = line::embed_key(line.key_sum[0], line.key_sum[1] ^ chunk[depth + 2]);
    let mut x = line.x0;
    params.field.add_products(&mut x, &[r; VARIABLES], &slope);
    (x, line.u[0] ^ line::scale(params, r, line.u[1]))
}

/// The answers of the first repetitions, and the hidden ones.
pub(crate) fn split_answers(answers: &[Gf128]) -> (&[Gf128], Hidden) {
    let public = answers.len() - 2 * HIDDEN;
    let mut hidden = [Gf128::ZERO; 2 * HIDDEN];
    hidden.copy_from_slice(&answers[public..]);
    (&answers[..public], hidden)
}
