//! The rounding of a nonce: a discrete Gaussian of deviation 16 around a real centre, from Glaze's table and a coin that
//! keeps a value at the same rate for each centre. The table is symmetric, so a try reads half of it. No branch or index
//! depends on a secret, apart from the verdicts of tries, which are opened.
use crate::stream::Four;
use crate::stream::LANES;
use crate::stream::Lanes;
use crate::stream::WORDS;
use core::hint::black_box;
use glaze::tables::ROUND;
use zeroize::Zeroizing;

/// The values 0 to 208 have a mass above zero. The table is filled to a multiple of four.
const PLACES: usize = 212;
const TOP: u64 = 1 << 63;

/// The running sums of the masses of 0, 1, 2, ..., from the sum of all masses below zero.
pub struct Rounder {
    /// The high and the low words of the sums, each with its top bit turned so that signed order is unsigned order.
    high: [i64; PLACES],
    low: [i64; PLACES],
    /// The sum of the masses below zero, and of all masses.
    below: u128,
    all: u128,
}

/// floor(2^80 exp(-7/8 - 1/2048) / k!).
const KEEP: [u128; 22] = [
    503_709_246_968_708_096_794_221,
    503_709_246_968_708_096_794_221,
    251_854_623_484_354_048_397_110,
    83_951_541_161_451_349_465_703,
    20_987_885_290_362_837_366_425,
    4_197_577_058_072_567_473_285,
    699_596_176_345_427_912_214,
    99_942_310_906_489_701_744,
    12_492_788_863_311_212_718,
    1_388_087_651_479_023_635,
    138_808_765_147_902_363,
    12_618_978_649_809_305,
    1_051_581_554_150_775,
    80_890_888_780_828,
    5_777_920_627_202,
    385_194_708_480,
    24_074_669_280,
    1_416_157_016,
    78_675_389,
    4_140_809,
    207_040,
    9_859,
];

/// floor(a b / 2^80), for a and b under 2^81.
#[inline(always)]
fn mul(a: u128, b: u128) -> u128 {
    let (a0, a1, b0, b1) = (a as u64 as u128, (a >> 64) as u64, b as u64 as u128, (b >> 64) as u64);
    let cross = (a1 as u128).wrapping_mul(b0).wrapping_add(a0.wrapping_mul(b1 as u128));
    let middle = cross.wrapping_add(a0.wrapping_mul(b0) >> 64);
    ((a1.wrapping_mul(b1) as u128) << 48).wrapping_add(middle >> 16)
}

/// 2^80 exp((2 y f - f^2) / 512 - 7/16) for four values y and fractions f with 64 bits after the point, side by side.
#[inline(always)]
fn keep(y: [i64; LANES], f: [i128; LANES]) -> [u128; LANES] {
    let (mut x, mut e) = ([0u128; LANES], [KEEP[KEEP.len() - 1]; LANES]);
    for l in 0..LANES {
        let (y, f) = (y[l] as i128, f[l] as i64 as i128);
        let square = f.wrapping_mul(f).wrapping_neg() >> 57;
        x[l] = (y.wrapping_mul(f) << 8).wrapping_add(square).wrapping_add(897 << 69) as u128;
    }
    for k in (0..KEEP.len() - 1).rev() {
        for l in 0..LANES {
            e[l] = KEEP[k].wrapping_add(mul(e[l], x[l]));
        }
    }
    e
}

impl Rounder {
    /// Builds the sums.
    pub fn new() -> Rounder {
        let mut below = 0;
        for y in 1..ROUND.len() {
            below += ROUND[y];
        }
        let (mut high, mut low, mut sum) = ([0; PLACES], [0; PLACES], below);
        for y in 0..PLACES {
            sum += ROUND[y];
            (high[y], low[y]) = (((sum >> 64) as u64 ^ TOP) as i64, (sum as u64 ^ TOP) as i64);
        }
        Rounder { high, low, below, all: sum }
    }

    /// The value y that a word names, and a mask that is zero where the word lies past all masses. A word below the mass
    /// of zero is mirrored.
    #[inline(always)]
    fn value(&self, u: u128) -> (i64, u64) {
        let minus = (black_box(u.overflowing_sub(self.below).1 as u64)).wrapping_neg();
        let mirror = (self.all - 1).wrapping_sub(u);
        let high = (u >> 64) as u64 ^ (minus & ((u >> 64) as u64 ^ (mirror >> 64) as u64));
        let low = u as u64 ^ (minus & (u as u64 ^ mirror as u64));
        let (high, low) = ((high ^ TOP) as i64, (low ^ TOP) as i64);
        let mut above = 0i64;
        for i in 0..PLACES {
            let less = (high < self.high[i]) | ((high == self.high[i]) & (low < self.low[i]));
            above = above.wrapping_add(less as i64);
        }
        let inside = black_box((above.wrapping_neg() >> 63) as u64);
        let y = (PLACES as i64).wrapping_sub(above);
        ((y ^ minus as i64).wrapping_sub(minus as i64), inside)
    }

    /// Four tries, for centres with 64 bits after the point. A try reads the high and the low half of the word for the
    /// table, and a coin of 80 bits. It gives a value, and whether it is kept.
    pub fn tries(
        &self,
        centres: [i128; LANES],
        words: &[Lanes],
        coins: [u128; LANES],
    ) -> ([i64; LANES], [bool; LANES]) {
        let (mut y, mut z, mut f, mut inside) = ([0; LANES], [0; LANES], [0; LANES], [0; LANES]);
        for l in 0..LANES {
            let base = centres[l].wrapping_add(1 << 63) >> 64;
            f[l] = centres[l].wrapping_sub(base << 64);
            (y[l], inside[l]) = self.value((words[0][l] as u128) << 64 | words[1][l] as u128);
            z[l] = (base as i64).wrapping_add(y[l]);
        }
        let (chance, mut kept) = (keep(y, f), [false; LANES]);
        for l in 0..LANES {
            kept[l] = ct::open((coins[l].wrapping_sub(chance[l]) >> 127) as u64 & inside[l] != 0);
        }
        (z, kept)
    }

    /// Rounds all centres. Four streams on 64 fresh secret bytes each give five tries from a block of 17 words. Try n
    /// reads the words 3 n and 3 n + 1 for the table, and its coin is word 3 n + 2 below 16 bits of the last two words,
    /// from bit 16 n on. The places wait in a line, four take a try at a time, and one that is not kept goes to the end.
    pub fn all(&self, seed: &[u8; 64], centres: &[[i128; 256]], out: &mut [[i64; 256]]) {
        let mut four = Four::private("pingo/round", seed);
        let mut block = Zeroizing::new([[0u64; LANES]; WORDS]);
        let mut line = Vec::with_capacity(2 * 256 * centres.len());
        for p in 0..256 * centres.len() {
            line.push(p);
        }
        let (mut at, mut turn) = (0, 0);
        while at < line.len() {
            if turn % 5 == 0 {
                block.copy_from_slice(four.block());
            }
            let count = LANES.min(line.len() - at);
            let (mut c, mut coins, n) = ([0; LANES], [0; LANES], turn % 5);
            for l in 0..count {
                c[l] = centres[line[at + l] / 256][line[at + l] % 256];
                let top = (block[15 + n / 4][l] >> (16 * (n % 4))) as u16;
                coins[l] = (top as u128) << 64 | block[3 * n + 2][l] as u128;
            }
            let (z, kept) = self.tries(c, &block[3 * n..3 * n + 2], coins);
            for l in 0..count {
                let p = line[at + l];
                if kept[l] {
                    out[p / 256][p % 256] = z[l];
                } else {
                    line.push(p);
                }
            }
            (at, turn) = (at + count, turn + 1);
        }
    }
}

impl Default for Rounder {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::latent::tests::lines;

    /// The chance to keep a value: the program's, and the exact one beside it. A coin below it keeps the value.
    #[test]
    fn vector_coins() {
        let (r, all) = (Rounder::new(), lines("k"));
        assert_eq!(all.len(), 60);
        for w in all {
            let (y, f, chance) = (w[0] as i64, w[1], w[2] as u128);
            assert!(keep([y; LANES], [f; LANES]) == [chance; LANES] && w[2] <= w[3] && w[2] + 64 > w[3]);
            if y.abs() <= 208 {
                let word: u128 = (-208..y).map(|v: i64| ROUND[v.unsigned_abs() as usize]).sum();
                let words = [[(word >> 64) as u64; LANES], [word as u64; LANES]];
                let got = r.tries(
                    [f, f + (7 << 64), f, f - (1 << 90)],
                    &words,
                    [chance - 1, 0, chance, (1 << 80) - 1],
                );
                assert_eq!(got, ([y, y + 7, y, y - (1 << 26)], [true, true, false, false]));
            }
        }
        assert_eq!(r.tries([0; LANES], &[[u64::MAX; LANES]; 2], [0; LANES]).1, [false; LANES]);
    }

    /// Each value takes exactly its mass of the 2^128 words, in the order of Glaze's table, and the leftover names none.
    #[test]
    fn each_value_has_its_mass() {
        let r = Rounder::new();
        let mut sum = 0;
        for y in -208i64..=208 {
            let mass = ROUND[y.unsigned_abs() as usize];
            assert_eq!((r.value(sum), r.value(sum + mass - 1)), ((y, u64::MAX), (y, u64::MAX)));
            sum += mass;
        }
        assert!(sum == r.all && ROUND[209] == 0 && r.value(sum).1 == 0 && r.value(u128::MAX).1 == 0);
    }

    #[test]
    fn all_places_are_rounded_around_their_centres() {
        let r = Rounder::new();
        let centre = |p: usize| ((p as i128 - 1000) << 70) + ((p as i128 % 5) << 62);
        let centres: Vec<[i128; 256]> =
            (0..11).map(|j| core::array::from_fn(|i| centre(256 * j + i))).collect();
        let (mut sum, mut sq) = ([0.0; 5], 0.0);
        for seed in 0..40 {
            let mut out = vec![[i64::MIN; 256]; 11];
            r.all(&[seed; 64], &centres, &mut out);
            for p in 0..2816 {
                let x = out[p / 256][p % 256] as f64 - centre(p) as f64 / 2f64.powi(64);
                (sum[p % 5], sq) = (sum[p % 5] + x, sq + x * x);
            }
        }
        // The margin on each mean lies under the distance of a half from the integers, so the coin is seen.
        let n = 40.0 * 2816.0;
        assert!(sum.iter().all(|s| (s / (n / 5.0)).abs() < 0.45) && (sq / n / 256.0 - 1.0).abs() < 0.02);
    }
}
