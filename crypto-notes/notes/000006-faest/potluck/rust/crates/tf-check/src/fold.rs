//! Evaluation of a wire's polynomial, in every lane of a tile, at one point of GF(2^128)^2.

use crate::tower::embed;
use crate::transcript::GATES;
use crate::vector::{Prefetcher, Vector, transpose_cells};
use crate::weights::{RUNS, outer_product};
use std::array::from_fn;
use tf_core::Gf128;

/// Groups of four rows are taken this many at a time, to stay in the first-level cache.
const GROUPS: usize = 16;

/// For each byte of the result, the 16 contributions that a group of four rows can make.
type Table = [[u8; 16]; 16];

/// The lane whose value [`Folder::fold`] puts at `place`.
pub fn lane_at(place: usize) -> usize {
    128 * (place % RUNS) + place / RUNS
}

/// A weighted sum over the gates of a lane, for 512 lanes at once and in constant time.
pub struct Folder {
    /// For wires of width 2 and 4.
    tables: [Vec<Table>; 2],
    /// Byte `p` of `nibbles[g][b]` holds group `g` of lane `8p + b`.
    nibbles: Vec<[Vector; 8]>,
}

impl Folder {
    /// Takes one weight per gate.
    pub fn new(weights: &[Gf128]) -> Self {
        let table = |group: &[Gf128]| {
            let mut sums = [Gf128::ZERO; 16];
            (1..16usize).for_each(|i| sums[i] = sums[i & (i - 1)] ^ group[i.trailing_zeros() as usize]);
            let sums = sums.map(Gf128::to_bytes);
            from_fn(|byte| from_fn(|i| sums[i][byte]))
        };
        let basis = [1, 2, 4, 8].map(embed);
        Self {
            tables: [2, 4]
                .map(|width| outer_product(weights, &basis[..width]).chunks(4).map(table).collect()),
            nibbles: vec![[Vector::ZERO; 8]; GROUPS],
        }
    }

    /// Folds one wire of a tile into 512 elements.
    #[inline(never)]
    pub fn fold(&mut self, wire: &[Vector], folded: &mut [Vector; 128], upcoming: &mut Prefetcher) {
        let tables = &self.tables[wire.len() / (4 * GATES)];
        assert_eq!(wire.len(), 4 * tables.len());
        folded.fill(Vector::ZERO);
        let folded = folded.as_chunks_mut::<8>().0;
        let low = Vector::from_words([0x0f0f_0f0f_0f0f_0f0f; 8]);
        for (rows, tables) in wire.chunks(4 * GROUPS).zip(tables.chunks(GROUPS)) {
            for (nibbles, &(mut cells)) in self.nibbles.iter_mut().zip(rows.as_chunks::<4>().0) {
                transpose_cells(&mut cells, 1);
                for bit in 0..4 {
                    (nibbles[bit], nibbles[bit + 4]) = (cells[bit] & low, cells[bit].shift_right(4) & low);
                }
            }
            // Two bytes of the result and two groups at a time fill the registers.
            for (pair, outputs) in folded.as_chunks_mut::<2>().0.iter_mut().enumerate() {
                let mut sums = *outputs;
                for (nibbles, tables) in self.nibbles.as_chunks::<2>().0.iter().zip(tables.as_chunks::<2>().0)
                {
                    upcoming.fetch(1);
                    for bit in 0..8 {
                        for byte in 0..2 {
                            let lookup =
                                |group: usize| nibbles[group][bit].lookup(&tables[group][2 * pair + byte]);
                            sums[byte][bit] ^= lookup(0) ^ lookup(1);
                        }
                    }
                }
                *outputs = sums;
            }
        }
        for bit in 0..8 {
            let mut bytes: [Vector; 16] = from_fn(|byte| folded[byte][bit]);
            transpose_cells(&mut bytes, 8);
            (0..16).for_each(|byte| folded[byte][bit] = bytes[byte]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tf_core::Prg;

    #[test]
    fn matches_a_bitwise_sum() {
        let mut prg = Prg::new([1; 32]);
        let weights = prg.blocks::<GATES>();
        for width in [2, 4] {
            let bits = prg.matrix(GATES * width, Vector::LANES);
            let wire: Vec<_> =
                (0..bits.rows()).flat_map(|row| Vector::load_rows::<1>(&bits, row, 0)).collect();
            let mut folded = [Vector::ZERO; 128];
            Folder::new(&weights).fold(&wire, &mut folded, &mut Prefetcher::new(&wire));
            for (place, &value) in Vector::elements(&folded).iter().enumerate() {
                let rows = (0..bits.rows()).filter(|&row| bits.get(row, lane_at(place)));
                assert_eq!(
                    value,
                    rows.fold(Gf128::ZERO, |sum, row| sum
                        ^ (weights[row / width] * embed(1 << (row % width))))
                );
            }
        }
    }
}
