//! An engine from its two parts: a circuit that evaluates blocks on public values, and the arithmetic under the
//! opening key, which reads nonces out of a block and multiplies by the lock keys.
use crate::engine::Engine;
use crate::gate::{CELLS, EXPONENTIAL_OFFSET, P4};
use crate::hash::Digest;
use graupel_fhe::MASK_OFFSET;
use graupel_fhe::lock::{LOCK_KEYS, Lock};
use graupel_fhe::nonce::NonceReader;
use graupel_fhe::opening::{Ciphertext, Fractions, ROW, Ring};

/// The homomorphic evaluation of the generator and of the rejection test. No call reads a secret.
pub trait Circuit {
    /// As [Engine::Block].
    type Block;
    /// As [Engine::Attempt].
    type Attempt;

    /// As [Engine::evaluate].
    fn evaluate(&self, vectors: &[u16]) -> Self::Block;
    /// As [Engine::bounds].
    fn bounds(&self, block: &Self::Block) -> Vec<u8>;
    /// As [Engine::digest].
    fn digest(&self, block: &Self::Block) -> Digest;
    /// The two ciphertexts of the main ring that hold the nonces, in slots, by ciphertext, half and prime.
    fn nonces<'a>(&self, block: &'a Self::Block) -> &'a [u32];
    /// As [Engine::attempt].
    fn attempt(&self, block: &mut Self::Block, k: usize) -> Self::Attempt;
    /// As [Engine::statistic], less the constant parts of the mask and of E.
    fn statistic(&self, attempt: &Self::Attempt, c: &[i64; ROW], e: &[i64; ROW / 2]) -> Ciphertext;
    /// As [Engine::reject_bit].
    fn reject_bit(&self, attempt: &Self::Attempt, refused: &[bool; CELLS]) -> Ciphertext;
}

/// A circuit with the tables under the opening key.
pub struct Assembled<C> {
    circuit: C,
    reader: NonceReader,
    lock: Lock,
    ring: Ring,
}

impl<C> Assembled<C> {
    /// From the circuit and the lock of one table.
    pub fn new(circuit: C, lock: Lock) -> Self {
        Self { circuit, reader: NonceReader::new(), lock, ring: Ring::new() }
    }

    /// The circuit.
    pub fn circuit(&self) -> &C {
        &self.circuit
    }

    /// The read-outs of the nonces.
    pub fn reader(&self) -> &NonceReader {
        &self.reader
    }
}

impl<C: Circuit> Engine for Assembled<C> {
    type Block = C::Block;
    type Attempt = C::Attempt;

    fn evaluate(&self, vectors: &[u16]) -> Self::Block {
        self.circuit.evaluate(vectors)
    }

    fn bounds(&self, block: &Self::Block) -> Vec<u8> {
        self.circuit.bounds(block)
    }

    fn digest(&self, block: &Self::Block) -> Digest {
        self.circuit.digest(block)
    }

    fn nonce_shares(&self, block: &Self::Block, share: &[u32], first: bool) -> Fractions {
        self.ring.residue_fractions(&self.reader.shares(self.circuit.nonces(block), share, first))
    }

    fn attempt(&self, block: &mut Self::Block, k: usize) -> Self::Attempt {
        self.circuit.attempt(block, k)
    }

    fn statistic(&self, attempt: &Self::Attempt, c: &[i64; ROW], e: &[i64; ROW / 2]) -> Ciphertext {
        let mut v = self.circuit.statistic(attempt, c, e);
        self.ring.add_constant(&mut v, (MASK_OFFSET + EXPONENTIAL_OFFSET) % P4, P4);
        v
    }

    fn reject_bit(&self, attempt: &Self::Attempt, refused: &[bool; CELLS]) -> Ciphertext {
        self.circuit.reject_bit(attempt, refused)
    }

    fn lock_products(&self, delta: &Ciphertext, reject: &Ciphertext, first: bool) -> [Ciphertext; LOCK_KEYS] {
        self.lock.products(delta, reject, first)
    }
}
