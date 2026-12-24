//! An engine that evaluates each block once for all the parties of one process, as a simulation of many parties
//! needs. Each party gets a copy of the block, which shares all ciphertexts but those of nonces. The time of
//! the evaluation is charged to each party that the memo serves, which is right on a meter with threaded parties.
use graupel::engine::Engine;
use graupel::gate::CELLS;
use graupel::hash::Digest;
use graupel_fhe::lock::LOCK_KEYS;
use graupel_fhe::opening::{Ciphertext, Fractions, ROW};
use harness::meter::{charge, measured};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

/// The public vectors, their block, and the times of its evaluation.
type Kept<B> = (Vec<u16>, B, (f64, f64));

pub struct Memo<E: Engine> {
    pub inner: E,
    last: Mutex<Option<Kept<E::Block>>>,
    serves: AtomicBool,
}

impl<E: Engine> Memo<E> {
    pub fn new(inner: E) -> Self {
        Self { inner, last: Mutex::new(None), serves: AtomicBool::new(true) }
    }

    /// Turns the memo on or off. While it is off, each call evaluates and nothing is kept.
    pub fn serve(&self, on: bool) {
        self.serves.store(on, Ordering::Relaxed);
        self.forget();
    }

    /// Drops the block that the memo keeps, so that the next evaluation is paid for again.
    pub fn forget(&self) {
        *self.last.lock().unwrap() = None;
    }
}

/// The bounds of the block that the memo keeps, as numbers.
pub fn last_bounds<E: Engine>(memo: &Memo<E>) -> Vec<f64> {
    let last = memo.last.lock().unwrap();
    let bytes = memo.inner.bounds(&last.as_ref().expect("a block was evaluated").1);
    bytes.chunks(8).map(|b| f64::from_le_bytes(b.try_into().unwrap())).collect()
}

/// The public vectors of the block that the memo keeps.
pub fn last_vectors<E: Engine>(memo: &Memo<E>) -> Vec<u16> {
    memo.last.lock().unwrap().as_ref().expect("a block was evaluated").0.clone()
}

impl<E: Engine> Engine for Memo<E>
where
    E::Block: Clone,
{
    type Block = E::Block;
    type Attempt = E::Attempt;

    fn evaluate(&self, vectors: &[u16]) -> Self::Block {
        if !self.serves.load(Ordering::Relaxed) {
            return self.inner.evaluate(vectors);
        }
        let mut last = self.last.lock().unwrap();
        if let Some((cached, block, times)) = &*last
            && cached[..] == *vectors
        {
            charge(*times);
            return block.clone();
        }
        let (block, times) = measured(|| self.inner.evaluate(vectors));
        *last = Some((vectors.to_vec(), block.clone(), times));
        block
    }
    fn bounds(&self, block: &Self::Block) -> Vec<u8> {
        self.inner.bounds(block)
    }
    fn digest(&self, block: &Self::Block) -> Digest {
        self.inner.digest(block)
    }
    fn nonce_shares(&self, block: &Self::Block, share: &[u32], first: bool) -> Fractions {
        self.inner.nonce_shares(block, share, first)
    }
    fn attempt(&self, block: &mut Self::Block, k: usize) -> Self::Attempt {
        self.inner.attempt(block, k)
    }
    fn statistic(&self, attempt: &Self::Attempt, c: &[i64; ROW], e: &[i64; ROW / 2]) -> Ciphertext {
        self.inner.statistic(attempt, c, e)
    }
    fn reject_bit(&self, attempt: &Self::Attempt, refused: &[bool; CELLS]) -> Ciphertext {
        self.inner.reject_bit(attempt, refused)
    }
    fn lock_products(&self, delta: &Ciphertext, reject: &Ciphertext, first: bool) -> [Ciphertext; LOCK_KEYS] {
        self.inner.lock_products(delta, reject, first)
    }
}
