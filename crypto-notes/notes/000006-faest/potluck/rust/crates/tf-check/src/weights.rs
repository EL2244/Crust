//! The random weights that combine all relations, tiles and lanes.
//!
//! A *run* is 128 consecutive lanes. A relation in lane `j` of a run weighs `θ^j` times the *key*,
//! which is the product of one coin each for the relation, the tile and the run. With keys written
//! as polynomials in θ over F2, a weighted sum of bits is a sum of carryless products. θ has to be
//! random: errors lie in GF(16), over which 128 fixed elements are never independent.

use crate::Committee;
use crate::Transcript;
use crate::vector::Vector;
use tf_core::{BitMatrix, Gf128};
use tf_net::{Error, Result};

/// The number of runs in a tile.
pub const RUNS: usize = Vector::LANES / 128;

/// The coins for one kind of gate.
pub struct KindWeights {
    pub relations: Vec<Gf128>,
    pub tiles: Vec<Gf128>,
}

pub struct Weights {
    /// The first 256 powers of θ.
    pub powers: Vec<Gf128>,
    /// The linear map from an element to its polynomial in θ.
    to_polynomial: BitMatrix,
    runs: Vec<Gf128>,
    pub kinds: Vec<KindWeights>,
    /// One coin for each 512 products in GF(2^128).
    pub large_products: Vec<Gf128>,
}

impl Weights {
    /// Fails if θ lies in a subfield or a coin is zero. That has probability about 2^-64 even if
    /// everybody is honest.
    pub fn toss(committee: &mut dyn Committee, transcript: &Transcript) -> Result<Self> {
        let sizes = transcript.kinds.iter().map(|kind| (kind.gate.relations.len(), kind.tiles.len()));
        let large = transcript.large_products.len().div_ceil(Vector::LANES);
        let mut coins =
            committee.toss(1 + RUNS + large + sizes.clone().map(|(a, b)| a + b).sum::<usize>())?;
        let powers: Vec<_> =
            std::iter::successors(Some(Gf128::ONE), |&power| Some(power * coins[0])).take(256).collect();
        let to_polynomial = coordinates(&powers[..128]).filter(|_| !coins.contains(&Gf128::ZERO));
        let mut take = |count| coins.split_off(coins.len() - count);
        Ok(Self {
            powers,
            to_polynomial: to_polynomial.ok_or(Error::Abort("degenerate coins"))?,
            runs: take(RUNS),
            kinds: sizes
                .map(|(relations, tiles)| KindWeights { relations: take(relations), tiles: take(tiles) })
                .collect(),
            large_products: take(large),
        })
    }

    /// The weight of a lane within its tile.
    pub fn lane(&self, lane: usize) -> Gf128 {
        self.runs[lane / 128] * self.powers[lane % 128]
    }

    /// The keys of one kind as polynomials in θ, by tile, relation and run.
    pub fn keys(&self, kind: &KindWeights) -> Vec<Gf128> {
        let keys = outer_product(&kind.tiles, &outer_product(&kind.relations, &self.runs));
        BitMatrix::from_elements(&keys).mix_lanes(&self.to_polynomial).to_elements()
    }
}

/// Every element of `slow` times every element of `fast`.
pub fn outer_product(slow: &[Gf128], fast: &[Gf128]) -> Vec<Gf128> {
    slow.iter().flat_map(|&a| fast.iter().map(move |&b| a * b)).collect()
}

/// The matrix that gives coordinates in `basis`, if those 128 public elements are a basis.
fn coordinates(basis: &[Gf128]) -> Option<BitMatrix> {
    let mut rows: Vec<_> = basis.iter().zip(0..).map(|(element, i)| [element.to_u128(), 1 << i]).collect();
    for bit in 0..128 {
        let found = (bit..128).find(|&row| rows[row][0] >> bit & 1 == 1)?;
        rows.swap(bit, found);
        let pivot = rows[bit];
        for row in &mut rows {
            let mask = (row[0] >> bit & 1).wrapping_neg();
            *row = [row[0] ^ pivot[0] & mask, row[1] ^ pivot[1] & mask];
        }
        rows[bit] = pivot;
    }
    Some(BitMatrix::from_elements(&rows.iter().map(|row| Gf128::new(row[1])).collect::<Vec<_>>()).transpose())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Shares;

    /// A committee whose coins are θ and then copies of one other element.
    struct Rigged([Gf128; 2]);

    impl Committee for Rigged {
        fn toss(&mut self, count: usize) -> Result<Vec<Gf128>> {
            Ok((0..count).map(|index| self.0[index.min(1)]).collect())
        }

        fn random(&mut self, _: usize) -> Result<Shares> {
            unreachable!()
        }

        fn reshare(&mut self, _: Vec<Gf128>) -> Result<Shares> {
            unreachable!()
        }

        fn open(&mut self, _: Shares) -> Result<Vec<Gf128>> {
            unreachable!()
        }
    }

    #[test]
    fn theta_in_a_subfield_and_zero_coins_are_rejected() {
        let element = tf_core::Prg::new([1; 32]).gf128();
        let norm = element * (0..64).fold(element, |power, _| power * power);
        let accepted = |coins| Weights::toss(&mut Rigged(coins), &Transcript::default()).is_ok();
        assert!(accepted([element, norm]) && !accepted([norm, element]) && !accepted([element, Gf128::ZERO]));
    }
}
