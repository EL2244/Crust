//! Signing in two steps, the first of which needs no message.

use crate::challenge::Challenge;
use crate::equations::{self, Vectors, dots, interleave};
use crate::field::embed_all;
use crate::hash::{self, Digest, Prefix};
use crate::keys::split_answers;
use crate::line::{self, Line};
use crate::{HIDDEN, Params, PublicKey, SecretKey, VARIABLES, blocks, tree};
use tf_core::{Gf128, guard::guarded_deep};

/// The hidden value: `alpha_0` and `alpha_1` of each of the last two repetitions.
pub type Hidden = [Gf128; 2 * HIDDEN];

/// What *Fin* needs of the part of a presignature that may be public.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Public {
    params: Params,
    salt: Gf128,
    /// For each tree, the sum of its leaf commitments. An opening determines all of them but one.
    commitment_sums: Vec<[Gf128; 2]>,
    /// For each tree, the second half of the key minus the leaves' shares of it.
    corrections: Vec<Gf128>,
    /// `alpha_1` of each repetition but the hidden ones.
    alpha1: Vec<Gf128>,
    prefix: Prefix,
}

tf_core::spare!(Public { params, salt, commitment_sums, corrections, alpha1, prefix });

/// The output of *Pre*.
pub struct Presignature {
    /// The part that may be public.
    pub public: Public,
    /// The hidden value.
    pub hidden: Hidden,
    /// The table from which the challenge selects; see [`tree`].
    pub table: Vec<Gf128>,
}

tf_core::spare!(Presignature { public, hidden, table });

impl SecretKey {
    pub(crate) fn presign_inner(&self, roots: &[Gf128], salt: Gf128) -> Presignature {
        let params = &self.public.params;
        let delta = Gf128::from_bytes(blocks::array(&self.x, 0));
        let second_half = Gf128::from_bytes(blocks::array(&self.x, 16));
        let (mut table, mut leaves, mut corrections) = (Vec::new(), Vec::new(), Vec::new());
        let (mut x0, mut u) = (Vec::new(), Vec::new());
        for e in 0..params.tau {
            let (seeds, sums) = tree::expand(params, salt, e, roots[e], delta);
            table.extend_from_slice(&sums);
            blocks::append_pairs(&mut leaves, &tree::commit(salt, e, &seeds));
            let line = Line::new(params, &line::fold(params, &tree::streams(salt, e, &seeds)));
            corrections.push(line.key_sum[1] ^ second_half);
            x0.push(line.x0);
            u.push(line.u);
        }
        table.push(delta);
        let commitments = hash::commitments(params, salt, &leaves, &corrections);
        let answers = self.answers(&x0, &u, &commitments);
        let (answers, hidden) = split_answers(&answers);
        let public = Public::new(&self.public, salt, &leaves, corrections, &commitments, answers);
        Presignature { public, hidden, table }
    }

    /// `alpha_0` and `alpha_1` of each repetition, from the coefficients of its lines.
    fn answers(&self, x0: &[[u16; VARIABLES]], u: &[[Gf128; 2]], commitments: &[Digest]) -> Vec<Gf128> {
        let (params, field) = (&self.public.params, self.public.params.field);
        let mut solution = [0; VARIABLES];
        solution.copy_from_slice(&embed_all(&self.x));
        let (x0, x) = (interleave(x0), interleave(&vec![solution; params.tau]));
        let vectors = Vectors::new(field, &x0);
        let equations = equations::expand(params, &self.public.seed);
        let count = equations.len();
        let (mut z0, mut z1) = (vec![0; params.tau * count], vec![0; params.tau * count]);
        for i in 0..count {
            let (mut product, linear) = (vectors.times(&equations[i]), vectors.dot_b(&equations[i]));
            let constant = dots(field, &product, &x0);
            equations::add(&mut product, &vectors.times_transpose(&equations[i]));
            let slope = dots(field, &product, &x);
            for e in 0..params.tau {
                z0[e * count + i] = constant[e];
                z1[e * count + i] = slope[e] ^ linear[e];
            }
        }
        let mut answers = Vec::with_capacity(2 * params.tau);
        for e in 0..params.tau {
            let matrix = hash::batching_matrix(params, &commitments[e]);
            answers.push(u[e][0] ^ line::batch(params, &matrix, &z0[e * count..(e + 1) * count]));
            answers.push(u[e][1] ^ line::batch(params, &matrix, &z1[e * count..(e + 1) * count]));
        }
        answers
    }
}

impl Presignature {
    /// *Fin*: the signature on the message with this [digest](hash::message). A second use of
    /// the same table reveals the key, so this takes the presignature by value.
    pub fn finish(self, message: &Digest) -> Option<Vec<u8>> {
        guarded_deep(|| self.finish_inner(message))
    }

    pub(crate) fn finish_inner(&self, message: &Digest) -> Option<Vec<u8>> {
        let params = &self.public.params;
        let id = self.public.prefix.signature_id(&self.hidden, message);
        let Some(challenge) = Challenge::find(params, id) else { return None };
        let selected = tree::select(params, &challenge.hidden, &self.table);
        Some(self.public.encode(&self.hidden, &challenge, &selected))
    }
}

impl Drop for Presignature {
    fn drop(&mut self) {
        tf_core::ct::wipe(&mut self.hidden);
        tf_core::ct::wipe(&mut self.table);
    }
}

fn sum(commitments: &[[Gf128; 2]]) -> [Gf128; 2] {
    let mut sum = [Gf128::ZERO; 2];
    for i in 0..commitments.len() {
        sum = [sum[0] ^ commitments[i][0], sum[1] ^ commitments[i][1]];
    }
    sum
}

/// The first `count` pairs of consecutive blocks.
fn pairs(blocks: &[Gf128], count: usize) -> Vec<[Gf128; 2]> {
    let mut pairs = Vec::with_capacity(count);
    for i in 0..count {
        pairs.push([blocks[2 * i], blocks[2 * i + 1]]);
    }
    pairs
}

impl Public {
    /// `leaves` holds all leaf commitments, `commitments` the [hash](hash::commitments) of each tree, and
    /// `answers` lists `alpha_0` and `alpha_1` of each repetition but the hidden ones.
    pub fn new(
        key: &PublicKey,
        salt: Gf128,
        leaves: &[u8],
        corrections: Vec<Gf128>,
        commitments: &[Digest],
        answers: &[Gf128],
    ) -> Self {
        let (params, count) = (key.params, key.params.leaves());
        let (mut commitment_sums, mut alpha1) = (Vec::new(), Vec::new());
        for e in 0..params.tau {
            let tree = blocks::parse(&leaves[32 * count * e..32 * count * (e + 1)]);
            commitment_sums.push(sum(&pairs(&tree, count)));
        }
        for e in 0..answers.len() / 2 {
            alpha1.push(answers[2 * e + 1]);
        }
        let prefix = Prefix::new(key, commitments, answers);
        Self { params, salt, commitment_sums, corrections, alpha1, prefix }
    }

    /// What the last hash needs.
    pub fn states(&self) -> &Prefix {
        &self.prefix
    }

    /// The signature, given the hidden value, the challenge and what it [selects](tree::select).
    pub fn encode(&self, hidden: &Hidden, challenge: &Challenge, selected: &[Gf128]) -> Vec<u8> {
        let (params, depth) = (&self.params, self.params.depth);
        assert!(selected.len() == params.tau * depth);
        let mut signature = Vec::with_capacity(params.signature_bytes());
        signature.extend_from_slice(&challenge.id);
        signature.extend_from_slice(&self.salt.to_bytes());
        signature.extend_from_slice(&challenge.nonce.to_le_bytes());
        let public = params.tau - HIDDEN;
        for e in 0..params.tau {
            let mut path = selected[e * depth..(e + 1) * depth].to_vec();
            path.reverse();
            let leaf = challenge.hidden[e];
            let seeds = tree::expand_except(params, self.salt, e, leaf, &mut path, true);
            let mut commitments = tree::commit(self.salt, e, &seeds);
            commitments[leaf] = self.commitment_sums[e];
            let alpha1 = if e < public { self.alpha1[e] } else { hidden[2 * (e - public) + 1] };
            blocks::append(&mut signature, &path);
            blocks::append(&mut signature, &sum(&commitments));
            blocks::append(&mut signature, &[self.corrections[e], alpha1]);
        }
        signature
    }

    /// The length of the encoding.
    pub const fn bytes(params: &Params) -> usize {
        16 * (1 + 4 * params.tau - HIDDEN) + Prefix::BYTES
    }

    /// The encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(Self::bytes(&self.params));
        bytes.extend_from_slice(&self.salt.to_bytes());
        blocks::append_pairs(&mut bytes, &self.commitment_sums);
        blocks::append(&mut bytes, &self.corrections);
        blocks::append(&mut bytes, &self.alpha1);
        bytes.extend_from_slice(&self.prefix.to_bytes());
        bytes
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    pub fn from_bytes(params: &Params, bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::bytes(params) {
            return None;
        }
        let (tau, length) = (params.tau, bytes.len() - Prefix::BYTES);
        let body = blocks::parse(&bytes[..length]);
        Some(Self {
            params: *params,
            salt: body[0],
            commitment_sums: pairs(&body[1..], tau),
            corrections: body[1 + 2 * tau..1 + 3 * tau].to_vec(),
            alpha1: body[1 + 3 * tau..].to_vec(),
            prefix: Prefix::from_bytes(params, &blocks::array(bytes, length)),
        })
    }
}
