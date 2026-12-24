//! The last challenge, with grinding (Algorithms 9 and 10).

use crate::Params;
use crate::hash::{Digest, xof};
use tf_core::{Gf128, aes::Aes128, shake::Xof};

/// The challenge that selects the leaves to hide. Everything here is public.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Challenge {
    /// `sig_id`.
    pub id: Digest,
    /// The grinding counter.
    pub nonce: u32,
    /// The hidden leaf of each tree.
    pub hidden: Vec<usize>,
}

impl Challenge {
    /// The hidden leaf of each tree.
    pub fn leaves(&self) -> &[usize] {
        &self.hidden
    }
}

struct Grinding {
    ciphers: [Aes128; 2],
    blocks: [u128; 2],
}

/// The next 96 bits.
fn block(material: &mut Xof<168>) -> u128 {
    let mut bytes = [0; 16];
    material.fill(&mut bytes[..12]);
    u128::from_le_bytes(bytes)
}

/// A key from the next 128 bits, with `top` in place of the last two.
fn cipher(material: &mut Xof<168>, top: u128) -> Aes128 {
    Aes128::new(Gf128::new(u128::from_le_bytes(material.bytes()) << 2 >> 2 | top << 126))
}

impl Grinding {
    fn new(id: &Digest) -> Self {
        let mut material = xof(5).absorb(id).finish();
        let blocks = [block(&mut material), block(&mut material)];
        Self { ciphers: [cipher(&mut material, 2), cipher(&mut material, 3)], blocks }
    }

    /// Ciphertext number `i` for each of `N` counters, starting at `first`.
    fn ciphertexts<const N: usize>(&self, i: usize, first: u32) -> [Gf128; N] {
        let mut blocks = [Gf128::ZERO; N];
        for k in 0..N {
            blocks[k] = Gf128::new(self.blocks[i] | u128::from(first + k as u32) << 96);
        }
        self.ciphers[i].encrypt(blocks)
    }

    /// The place of the least valid one among eight counters, or 8.
    fn least(&self, params: &Params, first: u32) -> usize {
        let (c0, c1) = (self.ciphertexts::<8>(0, first), self.ciphertexts::<8>(1, first));
        let mut k = 0;
        while k < 8 && !valid(params, c0[k], c1[k]) {
            k += 1;
        }
        k
    }

    fn challenge(&self, params: &Params, id: Digest, nonce: u32) -> Option<Challenge> {
        let (c0, c1) = (self.ciphertexts::<1>(0, nonce)[0], self.ciphertexts::<1>(1, nonce)[0]);
        if !valid(params, c0, c1) {
            return None;
        }
        let mut sponge = xof(6);
        sponge.absorb(&id).absorb(&nonce.to_le_bytes()).absorb(&c0.to_bytes()).absorb(&c1.to_bytes());
        let mut indices = sponge.finish();
        let mut hidden = Vec::with_capacity(params.tau);
        for _ in 0..params.tau {
            hidden.push(usize::from(u16::from_le_bytes(indices.bytes())) % params.leaves());
        }
        Some(Challenge { id, nonce, hidden })
    }
}

/// Each counter costs two encryptions, so `w - 1` bits are tested.
#[inline]
fn valid(params: &Params, c0: Gf128, c1: Gf128) -> bool {
    (c0 ^ c1).to_u128() & ((1 << (params.grinding - 1)) - 1) == 0
}

impl Challenge {
    /// The challenge for the least valid counter.
    pub fn find(params: &Params, id: Digest) -> Option<Self> {
        let grinding = Grinding::new(&id);
        let (mut first, mut k) = (0, grinding.least(params, 0));
        while k == 8 && first < u32::MAX - 7 {
            first += 8;
            k = grinding.least(params, first);
        }
        if k == 8 {
            return None;
        }
        grinding.challenge(params, id, first + k as u32)
    }

    /// The challenge for `nonce`, if that counter is valid.
    pub fn derive(params: &Params, id: Digest, nonce: u32) -> Option<Self> {
        Grinding::new(&id).challenge(params, id, nonce)
    }
}
