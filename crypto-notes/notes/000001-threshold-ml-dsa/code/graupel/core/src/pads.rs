//! Pairwise pads. Each pair of signers shares a key, and the pads of all signers on one input sum to zero. So the
//! coordinator learns a sum of honest shares only if all honest signers sent theirs on the same input.
use crate::arith::{add_all, sub_all};
use crate::hash::{self, Digest};
use zeroize::{Zeroize, Zeroizing};

/// The bytes of a pair key.
pub const PAIR_KEY: usize = 32;
/// The bytes of a value of the gate.
pub const GATE: usize = 32;

/// A signer's keys with the other signers, in the order of the signers.
pub struct Pads {
    signers: Vec<u8>,
    place: usize,
    keys: Zeroizing<Vec<u8>>,
}

impl Pads {
    /// Picks the keys of these signers from the keys with all parties. The party stands at this place of the list.
    pub fn new(all: &[u8], signers: &[u8], place: usize) -> Self {
        let mut keys = Zeroizing::new(Vec::with_capacity(PAIR_KEY * signers.len()));
        for k in 0..signers.len() {
            let at = PAIR_KEY * (signers[k] as usize - 1);
            keys.extend_from_slice(&all[at..at + PAIR_KEY]);
        }
        Self { signers: signers.to_vec(), place, keys }
    }

    /// Erases the keys. A later call of add, gate or gate_key panics.
    pub fn erase(&mut self) {
        (*self.keys).zeroize();
    }

    /// The key with the signer at another place.
    fn key(&self, other: usize) -> &[u8] {
        &self.keys[PAIR_KEY * other..PAIR_KEY * (other + 1)]
    }

    /// The pair's numbers, the lower first.
    fn pair(&self, other: usize) -> (u8, u8) {
        if self.place < other {
            (self.signers[self.place], self.signers[other])
        } else {
            (self.signers[other], self.signers[self.place])
        }
    }

    /// The sum of the pads of one pair on an input.
    fn add_pair(
        &self,
        other: usize,
        step: &[u8],
        view: &Digest,
        attempt: usize,
        source: Option<&Digest>,
        values: &mut [u64],
        modulus: u64,
    ) {
        let (low, high) = self.pair(other);
        let pad = hash::pad(self.key(other), step, low, high, view, attempt, source, values.len(), modulus);
        if self.place < other {
            add_all(values, &pad, modulus);
        } else {
            sub_all(values, &pad, modulus);
        }
    }

    /// Adds the pad on this input: the view so far, the attempt, and the hash of the ciphertexts that the values come
    /// from. The lower signer of a pair adds its stream, and the higher one takes it away. An input must serve once.
    pub fn add(
        &self,
        step: &[u8],
        view: &Digest,
        attempt: usize,
        source: Option<&Digest>,
        values: &mut [u64],
        modulus: u64,
    ) {
        for other in 0..self.signers.len() {
            if other != self.place {
                self.add_pair(other, step, view, attempt, source, values, modulus);
            }
        }
    }

    /// The value of the gate that the pair of this signer and the signer at place other owes to the signer at place
    /// to, one of the two, on a view.
    pub fn gate(&self, other: usize, view: &Digest, to: usize) -> [u8; GATE] {
        let (low, high) = self.pair(other);
        hash::view_key(self.key(other), low, high, view, self.signers[to])
    }

    /// The signer's key of the gate: the xor of the values that each other signer owes it. It is known only when every
    /// other signer has sent its value on the same view.
    pub fn gate_key(&self, view: &Digest) -> Zeroizing<[u8; GATE]> {
        let mut key = Zeroizing::new([0; GATE]);
        for other in 0..self.signers.len() {
            if other != self.place {
                let value = Zeroizing::new(self.gate(other, view, self.place));
                for b in 0..GATE {
                    key[b] ^= value[b];
                }
            }
        }
        key
    }
}
