//! The hash functions of Section 3.3, and the two that FAEST′ adds: SHAKE128 of the input followed by
//! one domain byte.

use crate::Params;
use crate::vole::VoleHash;
use tf_core::shake::Shake128;
use tf_core::{BitMatrix, Gf128};

/// A message digest, a label or a tree commitment.
pub type Digest = [u8; 32];
/// An `iv` or an `iv_pre`.
pub type Iv = [u8; 16];
/// The first challenge, which seeds VOLEHash.
pub type Chall1 = [u8; 136];
/// The second challenge, which seeds ZKHash.
pub type Chall2 = [u8; 56];

/// The domain byte of `H_0`.
pub const LEAF_KEY: u8 = 0;
/// The domain byte of `H_1`.
pub const COMMITMENT: u8 = 1;
/// The domain byte of `H_3`.
pub const RANDOMNESS: u8 = 3;
/// The domain byte of `H_4`.
pub const IV: u8 = 4;
/// The domain byte of `H_5`, whose input is `iv`, the gate number in 4 bytes, and a 16-byte label.
pub const GATE: u8 = 5;
/// The domain byte of `H_7`, with which a FAEST′ signer derives `iv_pre`.
pub const IV_PRE: u8 = 7;
/// The domain byte of `H_2^0`.
pub const MESSAGE: u8 = 8;
/// The domain byte of `H_2^1`.
pub const CHALL1: u8 = 9;
/// The domain byte of `H_2^2`.
pub const CHALL2: u8 = 10;
/// The domain byte of `H_2^3`.
pub const CHALL3: u8 = 11;
/// The domain byte of the hash that gives FAEST′ its label `lbl`.
pub const LABEL: u8 = 12;

/// Appends the domain byte and returns the first `N` bytes of the output.
pub(crate) fn finish<const N: usize>(sponge: &mut Shake128, domain: u8) -> [u8; N] {
    sponge.absorb(&[domain]).finish().bytes()
}

pub(crate) fn encode(elements: &[Gf128]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(16 * elements.len());
    for i in 0..elements.len() {
        bytes.extend_from_slice(&elements[i].to_bytes());
    }
    bytes
}

/// The `N` bytes from `start` on.
#[inline]
pub(crate) fn array<const N: usize>(bytes: &[u8], start: usize) -> [u8; N] {
    let mut out = [0; N];
    out.copy_from_slice(&bytes[start..start + N]);
    out
}

/// Reads `N` field elements; the last is padded with zeros if `bytes` ends inside it.
#[inline]
pub(crate) fn decode<const N: usize>(bytes: &[u8]) -> [Gf128; N] {
    let mut elements = [Gf128::ZERO; N];
    for i in 0..N {
        let (mut padded, length) = ([0; 16], (bytes.len() - 16 * i).min(16));
        padded[..length].copy_from_slice(&bytes[16 * i..16 * i + length]);
        elements[i] = Gf128::from_bytes(padded);
    }
    elements
}

/// `iv = H_4(iv_pre || label)`, where the label is `mu` in v3 and `lbl` in FAEST′.
pub fn iv(iv_pre: &Iv, label: &Digest) -> Iv {
    finish(Shake128::new().absorb(iv_pre).absorb(label), IV)
}

/// `uhash = H_0(iv)`, an element of `F2[x] / (x^384 + x^12 + x^3 + x^2 + 1)`.
pub fn leaf_key(iv: &Iv) -> [u8; 48] {
    finish(Shake128::new().absorb(iv), LEAF_KEY)
}

/// The leaf commitments of vector `i`.
fn vector<'a>(params: &Params, leaf_commitments: &'a [u8], i: usize) -> &'a [u8] {
    let width = params.leaf_commitment_bytes();
    &leaf_commitments[params.leaf_index(i, 0) * width..params.leaf_index(i + 1, 0) * width]
}

/// `H_1` of the vectors `first..=last`, at most eight of one length. Spare sponges repeat the last.
fn hash_vectors(params: &Params, leaf_commitments: &[u8], first: usize, last: usize) -> [Digest; 8] {
    if first == last {
        return [finish(Shake128::new().absorb(vector(params, leaf_commitments, first)), COMMITMENT); 8];
    }
    let (mut sponges, domain) = (Shake128::new().times8(), [COMMITMENT]);
    sponges.absorb([
        vector(params, leaf_commitments, first),
        vector(params, leaf_commitments, first + 1),
        vector(params, leaf_commitments, last.min(first + 2)),
        vector(params, leaf_commitments, last.min(first + 3)),
        vector(params, leaf_commitments, last.min(first + 4)),
        vector(params, leaf_commitments, last.min(first + 5)),
        vector(params, leaf_commitments, last.min(first + 6)),
        vector(params, leaf_commitments, last),
    ]);
    sponges.absorb([&domain, &domain, &domain, &domain, &domain, &domain, &domain, &domain]);
    sponges.finish()
}

/// `com`, from all leaf commitments in the order of [`Params::leaf_index`].
pub fn commitment(params: &Params, leaf_commitments: &[u8]) -> Digest {
    assert!(leaf_commitments.len() == params.leaves() * params.leaf_commitment_bytes());
    let (mut sponge, mut first) = (Shake128::new(), 0);
    while first < params.tau {
        // The deep vectors come first.
        let end = if first < params.deep_vectors() { params.deep_vectors() } else { params.tau };
        let count = (end - first).min(8);
        let digests = hash_vectors(params, leaf_commitments, first, first + count - 1);
        for i in 0..count {
            sponge.absorb(&digests[i]);
        }
        first += count;
    }
    finish(&mut sponge, COMMITMENT)
}

/// The first challenge; `label` is as in [`iv`].
pub fn chall1(label: &Digest, com: &Digest, c: &BitMatrix, c_mult: &BitMatrix, iv_pre: &Iv) -> Chall1 {
    let mut sponge = Shake128::new();
    sponge.absorb(label).absorb(com).absorb(&c.to_bytes()).absorb(&c_mult.to_bytes()).absorb(iv_pre);
    finish(&mut sponge, CHALL1)
}

/// The second challenge.
pub fn chall2(chall1: &Chall1, check: &VoleHash, d: &BitMatrix) -> Chall2 {
    let mut sponge = Shake128::new();
    sponge.absorb(chall1).absorb(&encode(&check.u)).absorb(&encode(&check.v)).absorb(&d.to_bytes());
    finish(&mut sponge, CHALL2)
}
