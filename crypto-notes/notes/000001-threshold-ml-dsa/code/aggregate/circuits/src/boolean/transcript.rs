//! The prover's transcript for the Boolean half. The verifiers run their own; whole proofs tie the two.
//! A level word picks its hash: the inner hash's transcript of specs/aggregate-proof-system.md, section 2,
//! or a chain of rounds as in section 3 of that file, under the labels of a flat form.
//! The file defines the `Sponge` that runs either one and the `Challenger` trait of draws.
use crate::boolean::field::E;
use crate::boolean::field::ED;
use crate::outer::hash::NO_SALT;
use crate::outer::hash::SQ;
use crate::outer::hash::Salt;
use crate::outer::sha_lanes::Chain;
use crate::outer::sha_lanes::Hash;
use crate::outer::sha_lanes::Single;
use crate::outer::sha_lanes::Strings;
use crate::outer::sha_lanes::Trial;
use crate::outer::sha_lanes::statement_key;
use crate::outer::transcript::Duplex;
/// A transcript: the inner hash's duplex, or the outer hash's chain of rounds if the level word names it.
#[derive(Clone)]
pub struct Sponge {
    /// The inner hash's duplex. Under the outer hash it takes no words, and no draw reads it.
    pub d: Duplex,
    /// The level word that picked the hash. Under the inner hash it is also the transcript's tag.
    pub level: u64,
    /// The outer hash's chain of rounds, if the level word names it. It then takes every absorb and draw.
    chain: Option<Chain>,
}
impl Sponge {
    /// Starts `Init(level)` under the inner hash with no salt.
    ///
    /// Panics if the level word names the outer hash.
    pub fn new(level: u64) -> Self {
        Self::salted(level, &NO_SALT)
    }
    /// Starts `Init(level)` under the inner hash with the given salt.
    ///
    /// Panics if the level word names the outer hash, since its rounds take a key.
    pub fn salted(level: u64, salt: &Salt) -> Self {
        assert!(Hash::of_level(level) == Hash::Keccak12, "a chain of calls takes a key");
        Self::made(level, salt, &[0; 8])
    }
    /// Starts the outer hash's rounds that the level word names, then absorbs the words `known`.
    ///
    /// The key of the rounds and trees comes from `known` and the level word by `statement_key`.
    /// Panics if the level word names the inner hash.
    pub fn keyed(level: u64, known: &[u64]) -> Self {
        let Hash::Sha512(class) = Hash::of_level(level) else { panic!("only a chain of calls takes a key") };
        let mut s = Self::made(
            level,
            &NO_SALT,
            &statement_key(&Single, Strings::of_level(level), class.number, known),
        );
        known.iter().for_each(|w| s.absorb(*w));
        s
    }
    /// Under the outer hash, the state from which the calls of the proof's trees start; `None` otherwise.
    pub fn tree_start(&self) -> Option<[u64; 8]> {
        self.chain.as_ref().map(|c| *c.tree_start())
    }
    /// Builds the duplex and, if the level word names the outer hash, the chain of rounds under `key`.
    fn made(level: u64, salt: &Salt, key: &[u64; 8]) -> Self {
        let (tag, class) = match Hash::of_level(level) {
            // The inner hash takes the level word as its tag; the outer hash's duplex takes tag 0 and stays
            // unused.
            Hash::Keccak12 => (level, None),
            Hash::Sha512(c) => (0, Some(c.number)),
        };
        Self {
            d: Duplex::salted(tag, salt),
            level,
            chain: class.map(|c| Chain::keyed(Single, Strings::of_level(level), key, c)),
        }
    }
    /// Under the outer hash, the open round for trials of a grinding nonce; `None` under the inner hash.
    pub fn trial(&self) -> Option<Trial> {
        self.chain.as_ref().map(Chain::trial)
    }
    /// Under the outer hash, the next `N` drawn words; `None` under the inner hash.
    fn squeeze_chain<const N: usize>(&mut self) -> Option<[u64; N]> {
        let chain = self.chain.as_mut()?;
        let o = crate::boolean::arr::from_fn(|_| chain.squeeze());
        Some(o)
    }
    /// Absorbs one word into the transcript that runs.
    pub fn absorb(&mut self, w: u64) {
        if let Some(chain) = &mut self.chain {
            return chain.absorb(w);
        }
        self.d.absorb(w);
    }
    /// Draws `n` challenges in `E`, each as one squeeze of its `ED` words.
    pub fn chals_long(&mut self, n: usize) -> Vec<E> {
        if self.chain.is_some() {
            return (0..n).map(|_| E(self.squeeze_n())).collect();
        }
        let v: Vec<[u64; SQ]> = (0..n).map(|_| self.d.squeeze(ED)).collect();
        v.iter().map(|o| E(crate::boolean::arr::from_fn(|i| o[i]))).collect()
    }
    /// Absorbs the count of bytes, then the bytes as little-endian words, the last one filled with zeros.
    pub fn absorb_bytes(&mut self, b: &[u8]) {
        self.absorb(b.len() as u64);
        for c in b.chunks(8) {
            let mut t = [0u8; 8];
            t[..c.len()].copy_from_slice(c);
            self.absorb(u64::from_le_bytes(t));
        }
    }
    /// Makes the duplex's pending call if fewer than `k` more words fit in it, so that `k` words share one
    /// call.
    pub fn room(&mut self, k: usize) {
        self.d.room(k);
    }
    /// Runs `Boundary` on the duplex: makes the pending call if a word is pending.
    pub fn boundary(&mut self) {
        self.d.boundary();
    }
    /// Makes the duplex's pending call, even with no word pending. Under the outer hash it does nothing.
    pub fn call(&mut self) {
        if self.chain.is_some() {
            return;
        }
        self.d.call();
    }
    /// Draws `N` words. Under the inner hash this is `Squeeze(N)`, so `N` is at most 7.
    pub fn squeeze_n<const N: usize>(&mut self) -> [u64; N] {
        if let Some(o) = self.squeeze_chain() {
            return o;
        }
        let o = self.d.squeeze(N);
        crate::boolean::arr::from_fn(|i| o[i])
    }
    /// Draws one word, as `ChalW`.
    pub fn squeeze(&mut self) -> u64 {
        self.squeeze_n::<1>()[0]
    }
}
/// The draws and absorbs of a prover over a `Sponge`.
pub trait Challenger {
    /// The transcript that the draws run on.
    fn sponge(&mut self) -> &mut Sponge;
    /// Absorbs the words `w`.
    fn observe(&mut self, w: &[u64]);
    /// Draws one challenge in `E`, as `ChalE`.
    fn challenge(&mut self) -> E;
    /// Draws `n` challenges at once, as the coordinates of a point or as batching weights.
    fn challenges(&mut self, n: usize) -> Vec<E>;
}
