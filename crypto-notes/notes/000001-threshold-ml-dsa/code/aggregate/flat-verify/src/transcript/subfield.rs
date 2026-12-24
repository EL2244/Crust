//! The transcript of the whole forms at category 1, whose coins lie in E_2 and stand for their images in E_4.
//! It follows moraine-flat.md, section 7, over the outer proof's rounds of aggregate-proof-system.md, section 3.
//! The first E_2 draw after read words takes the round's nonce, unless the verifier took one there itself.
use crate::Check;
use crate::Refusal;
use crate::Res;
use crate::e::E;
use crate::fp::Fp;
use crate::fq::F;
use crate::need;
use crate::pins::GRIND_EACH;
use crate::pins::GRIND_MU;
use crate::pins::GRIND_ROUNDS;
use crate::pins::GRIND_SKIP;
use crate::pins::GRIND_ZEROCHECK;
use aggregate_verify::outer::shared as outer;
use alloc::vec::Vec;

/// The map `lam_rho` for a drawn coin `rho`, which takes a claim over E_4 to E_2.
#[derive(Clone, Copy, Debug)]
pub struct Map(outer::Projection);
impl Map {
    /// Returns `lam_rho(e)`, embedded back in E_4.
    pub fn of(&self, e: E) -> E {
        E(outer::embed(self.0.of(e.0)))
    }
}
/// Returns the two words of an element that lies in the image of E_2, read through `lam_0`.
pub fn down(e: E) -> [u64; 2] {
    outer::Projection::new([0; 2]).of(e.0)
}
fn all_down(point: &[E]) -> Vec<[u64; 2]> {
    let mut out = Vec::with_capacity(point.len());
    for i in 0..point.len() {
        out.push(down(point[i]))
    }
    out
}
/// The check that a refusal of the outer proof's steps names.
fn named(failed: outer::Failed) -> Refusal {
    use aggregate_verify::Check as Outer;
    Refusal(match failed {
        outer::Failed::Length => Check::ProofShort,
        outer::Failed::Check(Outer::NonceBlock) => Check::NonceBlock,
        outer::Failed::Check(Outer::Slices) => Check::Slices,
        outer::Failed::Check(Outer::Grinding) => Check::OpeningNonce,
        outer::Failed::Check(Outer::Merkle) => Check::OpeningPaths,
        outer::Failed::Check(Outer::OpeningFinal) => Check::OpeningEnd,
        _ => Check::Opening,
    })
}
/// The check on a nonce that section 7 names. The nonces before eta and before link 1 have one grinding value.
fn nonce_check(bits: u32, first: bool) -> Check {
    if first {
        return Check::FirstNonce;
    }
    match bits {
        GRIND_ROUNDS => Check::RingNonce,
        GRIND_MU => Check::LinkNonce,
        GRIND_ZEROCHECK => Check::ZerocheckNonce,
        GRIND_SKIP => Check::SkipNonce,
        GRIND_EACH => Check::Grinding,
        _ => Check::PointNonce,
    }
}
/// N elements of E_2, two words each, embedded in E_4.
fn in_turn<const N: usize>(w: &[u64]) -> [E; N] {
    let mut out = [E::ZERO; N];
    for i in 0..N {
        out[i] = E(outer::embed([w[2 * i], w[2 * i + 1]]))
    }
    out
}
/// N elements of E_4, four words each.
fn whole_in_turn<const N: usize>(w: &[u64]) -> [E; N] {
    let mut out = [E::ZERO; N];
    for i in 0..N {
        out[i] = E([w[4 * i], w[4 * i + 1], w[4 * i + 2], w[4 * i + 3]])
    }
    out
}
/// n elements of E_2, low limbs first and then high limbs, embedded in E_4.
fn by_limbs(w: &[u64], n: usize) -> Vec<E> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(E(outer::embed([w[i], w[n + i]])))
    }
    out
}
/// The verifier's side of the transcript: it reads proof words and draws coins in the outer proof's rounds.
pub struct Reader<'a> {
    /// The outer proof's transcript, which holds the rounds, the nonce block and the proof.
    outer: outer::Transcript<'a>,
    /// True when words were absorbed after the last draw or nonce, so the next E_2 draw owes a nonce.
    fresh: bool,
    /// True once a nonce that a draw owed has failed; `finish` refuses it.
    missed: bool,
    /// True until the first nonce is taken.
    first: bool,
}
impl<'a> Reader<'a> {
    /// Starts the transcript for a system byte, the statement's words, the width NB of the nonce block and the proof.
    pub fn over(class: u8, statement: &[u64], nonce_bits: usize, proof: &'a [u64]) -> Res<Self> {
        match outer::Transcript::new(class, statement, nonce_bits, proof) {
            Ok(outer) => Ok(Self { outer, fresh: true, missed: false, first: true }),
            Err(failed) => Err(named(failed)),
        }
    }
    /// Absorbs words into the open message, so the next E_2 draw owes a nonce.
    pub fn absorb(&mut self, words: &[u64]) {
        self.fresh = true;
        self.outer.absorb(words)
    }
    /// Takes `n` proof words without absorbing them, as `Hint(n)` does.
    pub fn hints(&mut self, n: usize) -> Res<&'a [u64]> {
        match self.outer.hint(n) {
            Ok(w) => Ok(w),
            Err(_) => Err(Refusal(Check::ProofShort)),
        }
    }
    /// Takes `n` proof words and absorbs them.
    pub fn words(&mut self, n: usize) -> Res<&'a [u64]> {
        let w = self.hints(n)?;
        self.absorb(w);
        Ok(w)
    }
    /// Takes `N` proof words as an array and absorbs them.
    pub fn array<const N: usize>(&mut self) -> Res<[u64; N]> {
        let w = self.words(N)?;
        let mut out = [0; N];
        out.copy_from_slice(w);
        Ok(out)
    }
    /// `Read`: two proof words as an element of E_2, embedded in E_4.
    pub fn read_e(&mut self) -> Res<E> {
        Ok(E(outer::embed(self.array()?)))
    }
    /// `N` times `Read`, each element two consecutive words.
    pub fn read_es<const N: usize>(&mut self) -> Res<[E; N]> {
        Ok(in_turn(self.words(2 * N)?))
    }
    /// `N` times `Read4`, each element four consecutive words of E_4.
    pub fn read_whole<const N: usize>(&mut self) -> Res<[E; N]> {
        Ok(whole_in_turn(self.words(4 * N)?))
    }
    /// `ReadList(n)`: `2 n` words, limb-major, so limb 1 of element `i` is word `n + i`.
    pub fn read_list(&mut self, n: usize) -> Res<Vec<E>> {
        Ok(by_limbs(self.words(2 * n)?, n))
    }
    /// `ReadF`: one element of F from its proof words.
    pub fn read_f(&mut self) -> Res<F> {
        Ok(F::from_words(&self.array()?))
    }
    /// `ReadF'`: one element of F', one word a coordinate.
    pub fn read_fp(&mut self) -> Res<Fp> {
        Ok(Fp::from_words(&self.array()?))
    }
    /// Draws one word, with no nonce.
    pub fn draw(&mut self) -> u64 {
        self.fresh = false;
        self.outer.word()
    }
    /// Draws `N` words, with no nonce.
    fn draws<const N: usize>(&mut self) -> [u64; N] {
        let mut out = [0; N];
        for i in 0..N {
            out[i] = self.draw()
        }
        out
    }
    /// Takes the round's nonce if words were absorbed since the last draw or nonce, then draws `N` words.
    /// A failed nonce is noted and refused in `finish`, so the draws still go on.
    fn coin<const N: usize>(&mut self) -> [u64; N] {
        if !self.fresh {
            return self.draws();
        }
        let failed = self.grind(GRIND_EACH).is_err();
        self.missed |= failed;
        self.draws()
    }
    /// `Chal`: an element of E_2, embedded in E_4, after the round's nonce if one is owed.
    pub fn draw_e(&mut self) -> E {
        E(outer::embed(self.coin()))
    }
    /// `n` times `Chal`; only the first can owe a nonce.
    pub fn draw_es(&mut self, n: usize) -> Vec<E> {
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.draw_e())
        }
        out
    }
    /// `Chal4`: an element of E_4, after the round's nonce if one is owed.
    pub fn draw_whole(&mut self) -> E {
        E(self.coin())
    }
    /// Draws a coin `rho` in E_2, after the round's nonce if one is owed, and returns `lam_rho`.
    pub fn draw_map(&mut self) -> Map {
        let rho = self.coin();
        Map(outer::Projection::new(rho))
    }
    /// `ChalF`: an element of F, with no nonce; the verifier grinds before it where section 7 says so.
    pub fn draw_f(&mut self) -> F {
        F::from_draw(&self.draws())
    }
    /// `ChalF'`: an element of F', one drawn word a coordinate, with no nonce.
    pub fn draw_fp(&mut self) -> Fp {
        Fp::from_words(&self.draws())
    }
    /// `Nonce(bits)` for a grinding value `bits`; it settles the round's nonce and refuses if the test fails.
    pub fn grind(&mut self, bits: u32) -> Res<()> {
        let check = nonce_check(bits, self.first);
        self.fresh = false;
        self.first = false;
        need(self.outer.nonce(bits).is_ok(), check)
    }
    /// `Nonce(bits)`; here a nonce is the outer proof's for E_2 and E_4 coins alike, so it is `grind`.
    pub fn grind_subfield(&mut self, bits: u32) -> Res<()> {
        self.grind(bits)
    }
    /// Reads the root of the slot oracle and the first samples of the opening.
    pub fn first(&mut self) -> Res<outer::First> {
        match self.outer.first() {
            Ok(first) => Ok(first),
            Err(failed) => Err(named(failed)),
        }
    }
    /// The ring switch and the opening: the table's bits take `value` at the point of words and the point of bits.
    pub fn open(
        &mut self,
        shapes: (&[outer::Shape], usize),
        first: outer::First,
        (point, bit): (&[E], &[E]),
        value: E,
    ) -> Res<()> {
        match self.outer.open(shapes, first, (&all_down(point), &all_down(bit)), down(value)) {
            Ok(()) => Ok(()),
            Err(failed) => Err(named(failed)),
        }
    }
    /// Refuses a failed nonce of a round, then nonces or words that are left, as step 12 requires.
    pub fn finish(self) -> Res<()> {
        need(!self.missed, Check::Grinding)?;
        match self.outer.finish() {
            Ok(()) => Ok(()),
            Err(outer::Failed::Length) => Err(Refusal(Check::ProofLong)),
            Err(_) => Err(Refusal(Check::NoncesLeft)),
        }
    }
}
