//! The coin of an attempt: a geometric number on the grid of scores, 256 J_2 + 16 J_1 + J_0, from a chain of fair bits
//! and two alias tables.
#[cfg(any(test, feature = "dealer"))]
pub use dealt::*;

/// Bits of a threshold.
#[cfg(any(test, feature = "dealer"))]
pub const THRESHOLD_BITS: u32 = 43;
/// For J_0 and J_1, the chance to keep each cell, in units of 2^-43. A cell that is always kept is its own alias.
pub const THRESHOLDS: [[u64; 16]; 2] = [
    [
        0x00000000000,
        0x7ef835ec3be,
        0x7f7bf2b9d30,
        0x7f79c9487a2,
        0x7deaacc23d5,
        0x7ef3680ed27,
        0x7e176aa4b86,
        0x7d949fd56ad,
        0x7fd11ea9f76,
        0x7f78a4ca10b,
        0x7f206828a04,
        0x7ec8689b412,
        0x7e70a5f7abf,
        0x7e192013b69,
        0x7dc1d6c5540,
        0x7d6ac9e2946,
    ],
    [
        0x00000000000,
        0x715bc41bc49,
        0x77fa7278e57,
        0x75dad9c1b42,
        0x7eaccfea908,
        0x6ca5c48f1ef,
        0x60cfa452771,
        0x5ae73d32a76,
        0x7acb449b73d,
        0x75968409150,
        0x709a4491fb0,
        0x6bd420f03e8,
        0x6741cdde2a7,
        0x62e118fc086,
        0x5eafe7c1e43,
        0x5aac367cc48,
    ],
];
/// For J_0 and J_1, the alias of each cell.
pub const ALIASES: [[u64; 16]; 2] =
    [[0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 1, 1, 2, 4, 7], [0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 1, 1, 2, 3, 7]];

/// The coin by its definition, for a dealer in tests.
#[cfg(any(test, feature = "dealer"))]
mod dealt {
    use super::ALIASES;
    use super::THRESHOLD_BITS;
    use super::THRESHOLDS;
    use crate::params::Derived;
    use core::hint::black_box;
    use glaze::draw::Draw;

    /// All ones if x is zero, for x below 2^63.
    fn zero(x: u64) -> u64 {
        black_box(((x.wrapping_sub(1) as i64) >> 63) as u64)
    }

    /// The digit of a table for a cell and 43 fair bits, the first of them highest. The cell is kept if the threshold has
    /// a one at the place of the first zero.
    pub fn digit(table: usize, cell: u64, fair: u64) -> u64 {
        let (mut threshold, mut alias) = (0, 0);
        for c in 0..16 {
            let here = zero(cell ^ c as u64);
            threshold |= here & THRESHOLDS[table][c];
            alias |= here & ALIASES[table][c];
        }
        let mut z = !fair & ((1 << THRESHOLD_BITS) - 1);
        for i in 0..6 {
            z |= z >> (1 << i);
        }
        let drop = zero(threshold & (z ^ (z >> 1)));
        cell ^ (drop & (cell ^ alias))
    }

    /// The coin for the fair bits of the chain (the first lowest) and, for each table, a cell and 43 fair bits.
    pub fn of_bits(d: &Derived, chain: u64, cells: [u64; 2], fair: [u64; 2]) -> u16 {
        let (mut open, mut k) = (1, 0);
        for s in 0..d.row.chain {
            open &= chain >> s;
            k += open;
        }
        let top = (256 * k) ^ (zero(open ^ 1) & ((256 * k) ^ d.far as u64));
        (top + 16 * digit(1, cells[1], fair[1]) + digit(0, cells[0], fair[0])) as u16
    }

    /// One coin, as a dealer draws it in tests. The engine draws the same distribution on shared bits.
    pub fn draw(r: &mut Draw, d: &Derived) -> u16 {
        let (chain, low, high) = (r.u64(), r.u64(), r.u64());
        of_bits(d, chain, [low & 15, high & 15], [low >> 21, high >> 21])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params;
    use glaze::draw::Draw;

    /// The masses of a digit in units of 2^-47, counted through digit: the first zero at place t has chance 2^-t, and
    /// 43 ones have chance 2^-43.
    fn masses(table: usize) -> [u64; 16] {
        let mut out = [0; 16];
        for cell in 0..16 {
            for t in 1..=43 {
                let fair = ((1u64 << 43) - 1) ^ (1 << (43 - t));
                // The bits after the first zero do not matter.
                let cut = fair & !((1 << (43 - t)) - 1);
                assert_eq!(digit(table, cell, fair), digit(table, cell, cut));
                out[digit(table, cell, fair) as usize] += 1 << (43 - t);
            }
            out[digit(table, cell, (1 << 43) - 1) as usize] += 1;
        }
        out
    }

    #[test]
    fn digits_have_geometric_masses() {
        for (table, step) in [(0, 1.0), (1, 16.0)] {
            let weight = |j: usize| (-(j as f64) * step / 256.0).exp2();
            let total: f64 = (0..16).map(weight).sum();
            let got = masses(table);
            assert_eq!(got.iter().sum::<u64>(), 1 << 47);
            let off = |m: &[u64; 16]| {
                (0..16)
                    .map(|j| (m[j] as f64 / 2f64.powi(47) * total / weight(j) - 1.0).abs())
                    .fold(0.0, f64::max)
            };
            assert!(off(&got) < 2f64.powf(-43.0), "{}", off(&got).log2());
            // The control: four units of 2^-47 moved between two digits are seen.
            let mut moved = got;
            (moved[15], moved[14]) = (moved[15] + 4, moved[14] - 4);
            assert!(off(&moved) > 2f64.powf(-43.0));
        }
    }

    #[test]
    fn the_chain_counts_leading_ones() {
        for row in params::ROWS.iter() {
            let d = params::derive(row);
            for k in 0..row.chain {
                let chain = ((1u64 << k) - 1) | (u64::MAX << (k + 1));
                assert_eq!(of_bits(&d, chain, [0, 0], [0, 0]), 256 * k as u16);
            }
            assert_eq!(of_bits(&d, (1 << row.chain) - 1, [15, 15], [0, 0]), d.far + 255);
            assert!(d.far as usize >= 256 * row.chain && d.far < 1 << 13);
        }
    }

    #[test]
    fn coins_are_geometric() {
        let d = params::derive(&params::ROWS[4]);
        let mut r = Draw::new("pingo/test", &[b"coin"]);
        let n = 400_000;
        let coins: Vec<u16> = (0..n).map(|_| draw(&mut r, &d)).collect();
        for x in [1u16, 16, 100, 256, 700, 2000] {
            let want = (-(x as f64) / 256.0).exp2();
            let got = coins.iter().filter(|&&e| e >= x).count() as f64 / n as f64;
            assert!((got - want).abs() < 4.5 * (want * (1.0 - want) / n as f64).sqrt(), "{x}: {got} {want}");
        }
    }
}
