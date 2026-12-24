//! The transcript, the ring switch and the opening of the outer proof, for the flat form at 142 bits. The
//! caller fixes all shapes.

use crate::Check;
use crate::E;
use crate::Error;
use crate::check;
use crate::demand;
use crate::outer::embed::Lam;
use crate::outer::embed::dot;
use crate::outer::embed::eq_table;
use crate::outer::opening::Halves;
use crate::outer::opening::Points;
use crate::outer::opening::halves;
use crate::outer::opening::rounds;
use crate::outer::params::Level;
use crate::outer::params::grinding;
use crate::outer::params::nonce_width;
use crate::outer::params::pow_grind;
use crate::outer::rounds::Digest;
use crate::outer::rounds::Rounds;
use crate::outer::steps::key_of;
use crate::outer::steps::switch_claim;
use crate::outer::steps::switch_weight;
use crate::subfield::S2;
use alloc::vec::Vec;

/// Why a step refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failed {
    /// A shape lies outside its range, or the vector forms of the hash differ from the plain ones.
    Shape,
    /// The proof has too few words, or words are left.
    Length,
    /// A named check failed.
    Check(Check),
}
impl From<Error> for Failed {
    fn from(e: Error) -> Self {
        match e {
            Error::Encoding => Self::Shape,
            Error::Length => Self::Length,
            Error::Check(c) => Self::Check(c),
        }
    }
}
/// The transcript over a proof.
pub struct Transcript<'a>(Rounds<'a>);
/// The root of level 0, with the points and halves of its first fold.
pub struct First(Digest, Points, Halves);
/// A level: folds, rate, grinding value and queries.
pub type Shape = [usize; 4];
impl<'a> Transcript<'a> {
    /// The transcript after the words that the verifier knows, which give its key. It first tests the forms of the
    /// hash that this processor takes, as the loading of a system does.
    pub fn new(class: u8, known: &[u64], nonce_bits: usize, proof: &'a [u64]) -> Result<Self, Failed> {
        #[cfg(all(target_arch = "x86_64", feature = "vector"))]
        demand(crate::oracle::forms_agree(), Failed::Shape)?;
        let mut tr = Rounds::keyed(&key_of(class, known), class, nonce_bits, proof)?;
        tr.absorb(known);
        Ok(Self(tr))
    }
    /// Absorbs words.
    pub fn absorb(&mut self, w: &[u64]) {
        self.0.absorb(w)
    }
    /// n words, not absorbed.
    pub fn hint(&mut self, n: usize) -> Result<&'a [u64], Failed> {
        Ok(self.0.hint(n)?)
    }
    /// A drawn word.
    pub fn word(&mut self) -> u64 {
        self.0.word()
    }
    /// The next nonce. A grinding value out of range fails, and so does a nonce past the block's end. These two
    /// leave the transcript as it was.
    pub fn nonce(&mut self, grind: u32) -> Result<(), Failed> {
        let grind = grinding(grind.into())?;
        demand(self.0.holds_nonce(grind), Failed::Shape)?;
        Ok(self.0.nonce(grind)?)
    }
    /// Refuses a proof with words or nonces left.
    pub fn finish(&self) -> Result<(), Failed> {
        Ok(self.0.finish()?)
    }
    /// Reads the root and the first samples.
    pub fn first(&mut self) -> Result<First, Failed> {
        let root = self.0.digest()?;
        let ahead = Points::draw(&mut self.0)?;
        Ok(First(root, ahead, halves(&mut self.0)?))
    }
    /// Checks that the bits of the committed table take "value" at the point of words and the point of bits.
    pub fn open(
        &mut self,
        (shapes, columns): (&[Shape], usize),
        first: First,
        (point, bit): (&[[u64; 2]], &[[u64; 2]]),
        value: [u64; 2],
    ) -> Result<(), Failed> {
        let First(root, ahead, sent) = first;
        let levels = levels_of(shapes, columns, point.len())?;
        demand(bit.len() == 6, Failed::Shape)?;
        let slices = self.0.list(64)?;
        check(dot(&eq_table(&elements(bit)), &slices) == S2(value), Check::Slices)?;
        self.0.pow(6)?;
        let delta = eq_table(&self.0.chals(6));
        let opened = rounds(&mut self.0, &levels, root, switch_claim(&delta, slices), (ahead, sent))?;
        Ok(opened.close(switch_weight(&delta, elements(point), &opened.point))?)
    }
}
fn elements(words: &[[u64; 2]]) -> Vec<S2> {
    let mut out = Vec::with_capacity(words.len());
    for i in 0..words.len() {
        out.push(S2(words[i]))
    }
    out
}
/// The levels over 2^n words, in the ranges of Params, but level 0 may have depth 27 and over 64 columns.
fn levels_of(shapes: &[Shape], columns: usize, mut n: usize) -> Result<Vec<Level>, Failed> {
    demand(2 <= shapes.len() && shapes.len() <= 4, Failed::Shape)?;
    let mut levels = Vec::new();
    for i in 0..shapes.len() {
        let level = level_of(shapes[i], i, columns, n)?;
        n = level.n;
        levels.push(level)
    }
    Ok(levels)
}
/// Level i, on a table of 2^before entries.
fn level_of([k, rate, gq, t]: Shape, i: usize, columns: usize, before: usize) -> Result<Level, Failed> {
    demand(1 <= k && k <= 8 && k + 3 <= before && 1 <= t && t <= 256, Failed::Shape)?;
    let n = before - k;
    demand(1 <= rate && rate <= 27 && n + rate <= 27, Failed::Shape)?;
    demand(i > 0 || 1 <= columns && columns <= 1 << k, Failed::Shape)?;
    let words = if i == 0 { columns } else { 2 << k };
    Ok(Level { k, n, depth: n + rate, words, gq: grinding(gq as u64)?, t })
}
/// The bits of the nonce for a grinding value.
pub const fn width(grind: u32) -> usize {
    nonce_width(grind) as usize
}
/// The bits of the nonces from the ring switch on, for a table of 2^n words. It may panic on shapes that the
/// opening refuses.
pub fn opening_nonce_bits(shapes: &[Shape], mut n: usize) -> usize {
    let mut bits = width(pow_grind(6));
    for i in 0..shapes.len() {
        let shape = shapes[i];
        let (k, gq) = (shape[0], shape[2]);
        bits += k * width(pow_grind(4)) + (k - 1) * width(pow_grind(1)) + width(gq as u32);
        n -= k
    }
    bits + n * width(pow_grind(2))
}
/// The embedding of E2 in E4.
pub fn embed(z: [u64; 2]) -> [u64; 4] {
    crate::outer::embed::iota(S2(z)).0
}
/// The map lam_rho.
#[derive(Clone, Copy, Debug)]
pub struct Projection(Lam);
impl Projection {
    /// The map for this rho.
    pub fn new(rho: [u64; 2]) -> Self {
        Self(Lam::new(S2(rho)))
    }
    /// The image of e.
    pub fn of(&self, e: [u64; 4]) -> [u64; 2] {
        self.0.of(E(e)).0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn shapes_keep_their_ranges() {
        let good = [[4, 2, 20, 30], [3, 3, 18, 20]];
        let verdict = |at: usize, x: usize| {
            let mut s = good;
            s[1][at] = x;
            levels_of(&s, 16, 14).is_ok()
        };
        for (at, inside, outside) in
            [(0, 1, 0), (0, 7, 8), (1, 1, 0), (1, 20, 21), (2, 1, 0), (2, 56, 57), (3, 1, 0), (3, 256, 257)]
        {
            assert!(verdict(at, inside) && !verdict(at, outside), "field {at}")
        }
        assert!(levels_of(&[good[0], [8, 1, 1, 1]], 16, 20).is_ok());
        assert!(levels_of(&[good[0], [9, 1, 1, 1]], 16, 20).is_err());
        assert_eq!([0, 1, 16, 17].map(|c| levels_of(&good, c, 14).is_ok()), [false, true, true, false]);
        let count = |n: usize| levels_of(&vec![[1, 1, 1, 1]; n], 1, 14).is_ok();
        assert_eq!([0, 1, 2, 4, 5].map(count), [false, false, true, true, false]);
    }

    #[test]
    fn the_transcript_starts_from_the_known_words() {
        let mut chain = crate::oracle::Chain::keyed(&key_of(9, &[1, 2, 3]), 9);
        chain.absorb_words(&[1, 2, 3]);
        assert_eq!(Transcript::new(9, &[1, 2, 3], 0, &[]).unwrap().word(), chain.squeeze());
        let nonce = |grind| (0..64).any(|x| Transcript::new(9, &[], 64, &[x]).unwrap().nonce(grind).is_ok());
        assert_eq!([0, 1].map(nonce), [false, true]);
        let wide = |grind| Transcript::new(9, &[], 128, &[1, 1]).unwrap().nonce(grind);
        assert_eq!([0, 60].map(wide), [Err(Failed::Shape); 2]);
        let mut short = Transcript::new(9, &[1], 0, &[]).unwrap();
        assert!(short.nonce(1).is_err() && short.finish().is_ok());
    }

    /// With no level, an opening of zeros would pass under any root once its one nonce is found.
    #[test]
    fn an_opening_has_levels_and_six_bits() {
        let bits = width(pow_grind(6));
        let mut proof = vec![0; 1 + 4 + 20 + 128];
        let begun = |proof: &[u64]| {
            let mut tr = Transcript::new(9, &[], bits, proof).unwrap();
            (tr.first().is_ok() && tr.0.list(64).is_ok()).then_some(tr.0.pow(6).is_ok())
        };
        while !begun(&proof).unwrap() {
            proof[0] += 1
        }
        let open = |shapes: &[Shape], point: usize, bit: usize| {
            let mut tr = Transcript::new(9, &[], bits, &proof).unwrap();
            let first = tr.first().unwrap();
            tr.open((shapes, 1), first, (&vec![[0; 2]; point], &vec![[0; 2]; bit]), [0; 2])
        };
        assert_eq!(open(&[], 0, 6), Err(Failed::Shape));
        assert_eq!([0, 5, 7, 64].map(|bit| open(&[[1, 1, 1, 1]; 2], 8, bit)), [Err(Failed::Shape); 4]);
        // The nonce after the slices is tested: the proof ends there, so a good nonce gives Length.
        let after_slices = |proof: &[u64]| {
            let mut tr = Transcript::new(9, &[], bits, proof).unwrap();
            let first = tr.first().unwrap();
            tr.open((&[[1, 1, 1, 1]; 2], 1), first, (&[[0; 2]; 8], &[[0; 2]; 6]), [0; 2])
        };
        assert_eq!(after_slices(&proof), Err(Failed::Length));
        while begun(&proof).unwrap() {
            proof[0] += 1
        }
        assert_eq!(after_slices(&proof), Err(Failed::Check(Check::Grinding)));
    }
}
