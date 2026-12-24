//! The hash functions (Section 2.5.6): SHAKE128 of a domain byte and the input.

use crate::{HIDDEN, Params, PublicKey, blocks};
use tf_core::Gf128;
use tf_core::shake::{Shake128, keccak_f};

/// A 256-bit hash value.
pub type Digest = [u8; 32];

/// `XOF_domain`, before its input.
pub(crate) fn xof(domain: u8) -> Shake128 {
    let mut sponge = Shake128::new();
    sponge.absorb(&[domain]);
    sponge
}

/// `Hash_3`, the digest of the message.
pub fn message(message: &[u8]) -> Digest {
    xof(3).absorb(message).finish().bytes()
}

/// Part number `e` of `data`, or the last one if there are no more than `e`.
fn part(data: &[u8], parts: usize, e: usize) -> &[u8] {
    let (length, e) = (data.len() / parts, e.min(parts - 1));
    &data[e * length..(e + 1) * length]
}

/// Eight parts of `data`, from number `e` on.
fn eight_parts(data: &[u8], parts: usize, e: usize) -> [&[u8]; 8] {
    [
        part(data, parts, e),
        part(data, parts, e + 1),
        part(data, parts, e + 2),
        part(data, parts, e + 3),
        part(data, parts, e + 4),
        part(data, parts, e + 5),
        part(data, parts, e + 6),
        part(data, parts, e + 7),
    ]
}

/// `Hash_7` for every repetition. `leaves` holds all leaf commitments, one tree after the other.
pub fn commitments(params: &Params, salt: Gf128, leaves: &[u8], corrections: &[Gf128]) -> Vec<Digest> {
    let tau = params.tau;
    assert!(leaves.len() == tau * 32 * params.leaves() && corrections.len() == tau);
    let (mut heads, mut tails) = (Vec::new(), Vec::new());
    for e in 0..tau {
        heads.extend_from_slice(&[7, e as u8]);
        heads.extend_from_slice(&salt.to_bytes());
    }
    blocks::append(&mut tails, corrections);
    let mut digests = Vec::with_capacity(tau);
    for group in 0..(tau + 7) / 8 {
        // Eight hashes run side by side, so the last group repeats the last repetition.
        let first = 8 * group;
        let mut sponges = Shake128::new().times8();
        sponges.absorb(eight_parts(&heads, tau, first));
        sponges.absorb(eight_parts(leaves, tau, first));
        sponges.absorb(eight_parts(&tails, tau, first));
        digests.extend_from_slice(&sponges.finish::<32>()[..(tau - first).min(8)]);
    }
    digests
}

/// The batching matrix of one repetition, row by row.
pub fn batching_matrix(params: &Params, commitment: &Digest) -> Vec<u16> {
    let mut bytes = vec![0; 16 * params.equations()];
    xof(8).absorb(commitment).finish().fill(&mut bytes);
    params.field.parse(&bytes)
}

const RATE: usize = 168;

/// SHAKE128 part of the way through its input, in a form that can be stored.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Sponge {
    state: [u64; 25],
    position: usize,
}

tf_core::spare!(Sponge { state, position });

impl Sponge {
    fn new(domain: u8) -> Self {
        let mut sponge = Self { state: [0; 25], position: 0 };
        sponge.absorb(&[domain]);
        sponge
    }

    /// Adds `byte` to byte number `position` of the state.
    fn add(&mut self, position: usize, byte: u8) {
        self.state[position / 8] ^= u64::from(byte) << (8 * (position % 8));
    }

    fn absorb(&mut self, data: &[u8]) {
        for i in 0..data.len() {
            self.add(self.position, data[i]);
            self.position += 1;
            if self.position == RATE {
                keccak_f(&mut self.state);
                self.position = 0;
            }
        }
    }

    /// The digest of the input so far, followed by `rest`.
    fn finish(&self, rest: &[u8]) -> Digest {
        let mut sponge = self.clone();
        sponge.absorb(rest);
        sponge.add(sponge.position, 0x1f);
        sponge.add(RATE - 1, 0x80);
        keccak_f(&mut sponge.state);
        blocks::array(&sponge.to_bytes(), 0)
    }

    /// The state.
    fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(200);
        for i in 0..25 {
            bytes.extend_from_slice(&self.state[i].to_le_bytes());
        }
        bytes
    }

    /// The sponge with the state `bytes` after an input of `absorbed` bytes.
    fn from_bytes(bytes: &[u8], absorbed: usize) -> Self {
        let mut state = [0; 25];
        for i in 0..25 {
            state[i] = u64::from_le_bytes(blocks::array(bytes, 8 * i));
        }
        Self { state, position: absorbed % RATE }
    }
}

/// All that the last hash needs of the public part of a presignature: the states of `Hash_1` after
/// the public answers and of `Hash_2` after the key and the commitments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Prefix {
    answers: Sponge,
    identifier: Sponge,
}

tf_core::spare!(Prefix { answers, identifier });

impl Prefix {
    /// The length of the encoding.
    pub const BYTES: usize = 400;

    /// `answers` lists `alpha_0` and `alpha_1` of each repetition but the hidden ones.
    pub fn new(key: &PublicKey, commitments: &[Digest], answers: &[Gf128]) -> Self {
        assert!(commitments.len() == key.params.tau && answers.len() == 2 * (key.params.tau - HIDDEN));
        let mut prefix = Self { answers: Sponge::new(1), identifier: Sponge::new(2) };
        for i in 0..answers.len() {
            prefix.answers.absorb(&answers[i].to_bytes());
        }
        prefix.identifier.absorb(&key.to_bytes());
        for e in 0..commitments.len() {
            prefix.identifier.absorb(&commitments[e]);
        }
        prefix
    }

    /// `sig_id`, given the hidden answers and the digest of the message.
    pub fn signature_id(&self, hidden: &crate::Hidden, message: &Digest) -> Digest {
        let mut bytes = Vec::with_capacity(32 * HIDDEN);
        blocks::append(&mut bytes, hidden);
        let answers = self.answers.finish(&bytes);
        xof(4).absorb(&self.identifier.finish(&answers)).absorb(message).finish().bytes()
    }

    /// The encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = self.answers.to_bytes();
        bytes.extend_from_slice(&self.identifier.to_bytes());
        bytes
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    pub fn from_bytes(params: &Params, bytes: &[u8; Self::BYTES]) -> Self {
        Self {
            answers: Sponge::from_bytes(&bytes[..200], 1 + 32 * (params.tau - HIDDEN)),
            identifier: Sponge::from_bytes(&bytes[200..], 1 + PublicKey::BYTES + 32 * params.tau),
        }
    }
}
