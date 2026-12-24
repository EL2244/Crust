//! The transcript of the outer proof near category 3. It has no block of nonces.

use crate::Check;
use crate::E;
use crate::Error;
use crate::check;
use crate::inner_hash::passes;
use crate::oracle::Chain;
use crate::outer::keccak_layers::FrontTx;
use crate::subfield::Fe;
use aggregate_hash::frame::outer_tree;
use alloc::vec::Vec;

const D: usize = 4;
pub(crate) type Digest = [u64; DIGEST];
/// The words of a digest of the trees.
pub(crate) const DIGEST: usize = aggregate_hash::frame::LEVEL3_DIGEST;
/// The bits that each round must reach, and the bits of the field of the Keccak layers.
const TARGET: u32 = 206;
const SMALL_BITS: u32 = 192;

/// The grinding bits before a round of this degree in the Keccak layers.
pub(crate) fn front_bits(deg: u32) -> u32 {
    deg.checked_next_power_of_two().map_or(u32::BITS, u32::trailing_zeros) + TARGET - SMALL_BITS
}

/// The transcript over a proof.
pub(crate) struct Rounds<'a> {
    chain: Chain,
    proof: &'a [u64],
    at: usize,
}
impl<'a> Rounds<'a> {
    pub(crate) fn keyed(key: &[u64; 8], class: u8, proof: &'a [u64]) -> Self {
        Self { chain: Chain::keyed(key, class), proof, at: 0 }
    }
    pub(crate) fn absorb(&mut self, w: &[u64]) {
        self.chain.absorb_words(w)
    }
    /// n words, not absorbed.
    pub(crate) fn hint(&mut self, n: usize) -> Result<&'a [u64], Error> {
        let end = self.at.checked_add(n).ok_or(Error::Length)?;
        let w = self.proof.get(self.at..end).ok_or(Error::Length)?;
        self.at = end;
        Ok(w)
    }
    /// n words, absorbed.
    pub(crate) fn read(&mut self, n: usize) -> Result<&'a [u64], Error> {
        let w = self.hint(n)?;
        self.absorb(w);
        Ok(w)
    }
    fn element<F: Fe>(&mut self) -> Result<F, Error> {
        Ok(F::from_words(self.read(F::ED)?))
    }
    fn draw<F: Fe>(&mut self) -> F {
        let mut w = [0; D];
        w[..F::ED].fill_with(|| self.chain.squeeze());
        F::from_words(&w[..F::ED])
    }
    /// n elements, limb-major.
    pub(crate) fn list<F: Fe>(&mut self, n: usize) -> Result<Vec<F>, Error> {
        let w = self.read(n.checked_mul(F::ED).ok_or(Error::Length)?)?;
        let element = |e: usize| {
            let limbs: [u64; D] = core::array::from_fn(|l| if l < F::ED { w[l * n + e] } else { 0 });
            F::from_words(&limbs[..F::ED])
        };
        Ok((0..n).map(element).collect())
    }
    /// Refuses a proof with words left.
    pub(crate) fn finish(&self) -> Result<(), Error> {
        if self.at == self.proof.len() { Ok(()) } else { Err(Error::Length) }
    }
    pub(crate) fn read_e(&mut self) -> Result<E<D>, Error> {
        self.element()
    }
    pub(crate) fn chale(&mut self) -> E<D> {
        self.draw()
    }
    pub(crate) fn word(&mut self) -> u64 {
        self.chain.squeeze()
    }
    pub(crate) fn digest(&mut self) -> Result<Digest, Error> {
        self.read(DIGEST)?.try_into().map_err(|_| Error::Length)
    }
    /// Reads one word as the nonce and tests the next drawn word.
    pub(crate) fn grind(&mut self, g: u64) -> Result<(), Error> {
        if g == 0 {
            return Ok(());
        }
        let g = u32::try_from(g).map_err(|_| Error::Encoding)?;
        self.read(1)?;
        let w = self.chain.squeeze();
        check(passes(w, g), Check::Grinding)
    }
    /// The digests of rows or of pairs of nodes at these places of a tree.
    pub(crate) fn placed(
        &self,
        (level, height): (usize, usize),
        words: usize,
        index: &[u64],
        flat: &[u64],
    ) -> Vec<Digest> {
        self.chain.placed_level3((outer_tree(level), height as u8), words, index, flat)
    }
}
impl<F: Fe> FrontTx<F> for Rounds<'_> {
    fn read(&mut self) -> Result<F, Error> {
        self.element()
    }
    fn chal(&mut self) -> Result<F, Error> {
        Ok(self.draw())
    }
    fn pow(&mut self, deg: u32) -> Result<(), Error> {
        self.grind(front_bits(deg).into())
    }
    fn read_list(&mut self, n: usize) -> Result<Vec<F>, Error> {
        self.list(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::forms::level3::switch::Small;

    #[test]
    fn rounds_of_the_layers_reach_206_bits() {
        assert_eq!([1, 2, 3, 4, 5, 26].map(front_bits), [14, 15, 16, 16, 17, 19]);
        let passed = |deg: u32, nonce: u64| {
            let proof = [nonce];
            FrontTx::<Small>::pow(&mut Rounds::keyed(&[1; 8], 61, &proof), deg).is_ok()
        };
        let found: Vec<u64> = (0..1 << 17).filter(|&x| passed(1, x)).collect();
        assert!(!found.is_empty() && found.len() < 30);
        assert!(found.iter().any(|&x| !passed(8, x)))
    }
}
