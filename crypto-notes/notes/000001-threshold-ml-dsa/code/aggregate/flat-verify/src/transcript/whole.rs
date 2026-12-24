//! The transcript of the forms whose coins come from all of E: category 3, and the registered form at category 1.
//! It follows moraine-flat.md, section 2: the labels, the key `st`, the keyed trees and rounds, and GRIND.
use crate::Check;
use crate::Refusal;
use crate::Res;
use crate::e::E;
use crate::e::each_word;
use crate::fp::Fp;
use crate::fq::F;
use crate::need;
use crate::oracle::Chain;
use crate::oracle::Start;
pub use crate::oracle::list_start;
use crate::oracle::statement_key;
#[cfg(feature = "vector")]
use aggregate_hash::Strings;
use alloc::vec::Vec;

/// Words of a row's, node's or root's digest (`HW`): 4 at category 1 and 6 at category 3.
pub const DIGEST: usize = if cfg!(feature = "gf192") { 4 } else { 6 };
/// The labels of the trees, rounds and `st`: the flat-142 labels at category 1, the flat-203 labels at category 3.
#[cfg(feature = "vector")]
pub const STRINGS: Strings = if cfg!(feature = "gf192") { Strings::Flat142 } else { Strings::Flat };
/// The digest of a row, a node or a root.
pub type Digest = [u64; DIGEST];

/// The map of a claim into the field of the coins, which is the identity when coins come from all of E.
#[derive(Clone, Copy, Debug)]
pub struct Map;
impl Map {
    /// Returns the value unchanged.
    pub fn of(&self, e: E) -> E {
        e
    }
}
/// N elements, each from its words in turn.
fn in_turn<const N: usize>(w: &[u64]) -> [E; N] {
    let mut out = [E::ZERO; N];
    for i in 0..N {
        out[i] = E(each_word!(|l| w[E::WORDS * i + l]))
    }
    out
}
/// n elements, whose limbs l stand together from word l n on.
fn by_limbs(w: &[u64], n: usize) -> Vec<E> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(E(each_word!(|l| w[l * n + i])))
    }
    out
}
/// The transcript of one proof: its rounds under the key `st`, and the proof's words that are not yet read.
pub struct Reader<'a> {
    chain: Chain,
    rest: &'a [u64],
}
impl<'a> Reader<'a> {
    /// Reads N elements of E, absorbed; here the same as `read_es`.
    pub fn read_whole<const N: usize>(&mut self) -> Res<[E; N]> {
        self.read_es()
    }
    /// Draws one element of E; here the same as `draw_e`.
    pub fn draw_whole(&mut self) -> E {
        self.draw_e()
    }
    /// Returns the identity map and draws no coin.
    pub fn draw_map(&mut self) -> Map {
        Map
    }
    /// Does nothing, since these forms take no nonce of this kind.
    pub fn grind_subfield(&mut self, _: u32) -> Res<()> {
        Ok(())
    }
    /// Starts the transcript from the known words of message 0 and the system byte.
    ///
    /// The words give the key `st` of the rounds and trees, and are then absorbed.
    pub fn keyed(class: u8, statement: &[u64], proof: &'a [u64]) -> Self {
        let mut tr = Self { chain: Chain::keyed(&statement_key(class, statement), class), rest: proof };
        tr.absorb(statement);
        tr
    }
    /// The start of the calls on the rows and nodes of the proof's trees, keyed by `st`.
    pub fn tree_start(&self) -> Start {
        self.chain.tree_start()
    }
    /// Absorbs words that the verifier computed and that the proof does not carry.
    pub fn absorb(&mut self, words: &[u64]) {
        self.chain.absorb_words(words)
    }
    /// Hint: the next n words of the proof, not absorbed, such as rows and siblings that open under a root.
    /// It refuses a read past the proof's end.
    pub fn hints(&mut self, n: usize) -> Res<&'a [u64]> {
        let (w, rest) = self.rest.split_at_checked(n).ok_or(Refusal(Check::ProofShort))?;
        self.rest = rest;
        Ok(w)
    }
    /// The next n words of the proof, absorbed.
    pub fn words(&mut self, n: usize) -> Res<&'a [u64]> {
        let w = self.hints(n)?;
        self.absorb(w);
        Ok(w)
    }
    /// ReadRoot: the root of a tree, absorbed.
    pub fn read_root(&mut self) -> Res<Digest> {
        self.array()
    }
    /// The next N words of the proof, absorbed, as an array.
    pub fn array<const N: usize>(&mut self) -> Res<[u64; N]> {
        let w = self.words(N)?;
        let mut out = [0; N];
        out.copy_from_slice(w);
        Ok(out)
    }
    /// ReadE: one element of E, absorbed.
    pub fn read_e(&mut self) -> Res<E> {
        Ok(E(self.array()?))
    }
    /// N elements of E in turn, absorbed.
    pub fn read_es<const N: usize>(&mut self) -> Res<[E; N]> {
        Ok(in_turn(self.words(E::WORDS * N)?))
    }
    /// ReadList: n elements of E, sent limb-major, so that limb l of element i is word `l n + i`.
    pub fn read_list(&mut self, n: usize) -> Res<Vec<E>> {
        Ok(by_limbs(self.words(E::WORDS * n)?, n))
    }
    /// ReadF: one element of F from its words, absorbed.
    pub fn read_f(&mut self) -> Res<F> {
        Ok(F::from_words(&self.array()?))
    }
    /// ReadF': one element of F', one word a coordinate, absorbed.
    pub fn read_fp(&mut self) -> Res<Fp> {
        Ok(Fp::from_words(&self.array()?))
    }
    /// Draws one word.
    pub fn draw(&mut self) -> u64 {
        self.chain.squeeze()
    }
    /// Draws N words in turn.
    fn draws<const N: usize>(&mut self) -> [u64; N] {
        let mut out = [0; N];
        for i in 0..N {
            out[i] = self.draw()
        }
        out
    }
    /// ChalE: draws one element of E.
    pub fn draw_e(&mut self) -> E {
        E(self.draws())
    }
    /// Draws n elements of E in turn.
    pub fn draw_es(&mut self, n: usize) -> Vec<E> {
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.draw_e())
        }
        out
    }
    /// ChalF: draws one element of F.
    pub fn draw_f(&mut self) -> F {
        F::from_draw(&self.draws())
    }
    /// ChalF': draws one element of F', one word a coordinate.
    pub fn draw_fp(&mut self) -> Fp {
        Fp::from_words(&self.draws())
    }
    /// GRIND(bits): absorbs one proof word, draws one word and requires its `bits` low bits to be zero.
    ///
    /// GRIND(0) reads and draws nothing.
    pub fn grind(&mut self, bits: u32) -> Res<()> {
        if bits == 0 {
            return Ok(());
        }
        self.words(1)?;
        // The drawn word is used up, so later draws read on after it.
        let word = self.draw();
        need(word.trailing_zeros() >= bits, Check::Grinding)
    }
    /// Refuses a proof that has words left.
    pub fn finish(self) -> Res<()> {
        need(self.rest.is_empty(), Check::ProofLong)
    }
}
