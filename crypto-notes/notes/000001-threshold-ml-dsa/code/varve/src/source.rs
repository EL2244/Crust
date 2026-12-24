//! The coins of one process. Each draw hashes the seed with its owner, a context, a purpose and an index.
//! Purposes: 0 the ML-KEM key (64 bytes); 2 blinds and 4 dealt values (values); 1 and 5 capsules, 3 and 9
//! signatures, 6 the signing key, 7 the next phase and 8 a batch (32 bytes).
use crate::hash;
use crate::wire::{DIGEST, Digest};
use zeroize::Zeroizing;

/// A seed with its owner and the name of the session or run in which it is used.
pub struct Source {
    /// On the heap, so that a move leaves no copy.
    seed: Box<Zeroizing<[u8; 32]>>,
    owner: u16,
    context: Digest,
}

impl Source {
    /// The source of this seed.
    pub fn new(seed: &[u8; 32], owner: u16, context: &Digest) -> Source {
        Source { seed: Box::new(Zeroizing::new(*seed)), owner, context: *context }
    }

    /// What stands in the place of an erased source. Its draws are public.
    pub fn spent() -> Source {
        Source::new(&[0; 32], 0, &[0; DIGEST])
    }

    /// Whether this is an erased source.
    pub fn is_spent(&self) -> bool {
        self.owner == 0
    }

    /// The party whose seed it is.
    pub fn owner(&self) -> u16 {
        self.owner
    }

    /// The same seed in another context.
    pub fn under(&self, context: &Digest) -> Source {
        Source::new(&self.seed, self.owner, context)
    }

    /// The seed.
    pub fn seed(&self) -> &[u8; 32] {
        &self.seed
    }

    /// 32 bytes. Each purpose is drawn in one form alone.
    pub fn key(&self, purpose: u8, index: u16) -> Zeroizing<[u8; 32]> {
        Zeroizing::new(hash::draw_key(&self.seed, self.owner as u8, &self.context, purpose, index))
    }

    /// 64 bytes.
    pub fn wide(&self, purpose: u8, index: u16) -> Zeroizing<[u8; 64]> {
        Zeroizing::new(hash::draw_wide(&self.seed, self.owner as u8, &self.context, purpose, index))
    }

    /// n uniform values.
    pub fn values(&self, purpose: u8, index: u16, n: usize) -> Zeroizing<Vec<u16>> {
        Zeroizing::new(hash::draw_values(&self.seed, self.owner as u8, &self.context, purpose, index, n))
    }
}
