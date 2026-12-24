//! The parameter sets of the signing layer: scales, lifts, dithers, the key test and the window of the rejection test.
use crate::gauss::widths::Gaussian;

/// A parameter set. Index 0 is part 1, the polynomials that face s1, and index 1 is part 2, which faces s2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    /// The number that names the set.
    pub id: u32,
    /// The count that scales the widths. moulin-unaided and the forms on it take no more signers, and others may.
    pub signers: u32,
    /// The distribution of the key's coefficients.
    pub key: KeyDist,
    /// The scale of each part in u and in the Gram values.
    pub scales: [i64; 2],
    /// The lift of each part: P = 2 scale q lift + 1, so round_to_q takes lift x to about x/(2 scale).
    pub lifts: [u64; 2],
    /// The width of each part's dither: the deviation of a party's dither is width P/sqrt(signers) or just above.
    pub widths: [u64; 2],
    /// The caps of the key test: on G'_0, and on the sum of the squares of G'_1 to G'_127, where G' is the Gram values
    /// over scale_1^2.
    pub caps: [u64; 2],
    /// The window of the rejection test.
    pub window: [u64; 2],
    /// The margin at the edges of the ranges of HighBits that the pick scores.
    pub margin: i32,
    /// The dither that each party draws for each part where one honest party alone must supply it.
    pub dithers: [Gaussian; 2],
}

/// The set with this number.
pub fn named(id: usize) -> Option<Params> {
    let mut i = 0;
    while i < PARAM_SETS.len() {
        if PARAM_SETS[i].id as usize == id {
            return Some(PARAM_SETS[i]);
        }
        i += 1;
    }
    None
}

/// The polynomials of part 1.
pub const PART_1: usize = 5;
/// The polynomials of a vector shaped like s.
pub const POLYNOMIALS: usize = 11;

impl Params {
    /// The scale of polynomial b.
    pub fn scale(&self, b: usize) -> i64 {
        if b >= PART_1 { self.scales[1] } else { self.scales[0] }
    }

    /// The lift of coordinate g.
    pub fn lift(&self, g: usize) -> u64 {
        if g >= 256 * PART_1 { self.lifts[1] } else { self.lifts[0] }
    }
}

/// The wide key from signs e: s1_i is half of the sum over k of WIDE_S1[k] e_(1,280 k + i), and s2_i half of the sum
/// over k of WIDE_S2[k] e_(6,400 + 1,536 k + i).
pub const WIDE_KEY_SIGNS: usize = 12_544;
/// The weights of s1's signs.
pub const WIDE_S1: [i64; 5] = [1, 2, 4, 8, 15];
/// The weights of s2's signs.
pub const WIDE_S2: [i64; 4] = [1, 1, 2, 2];

/// The distribution of the key's coefficients.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyDist {
    /// FIPS 204's own: s1 and s2 uniform on [-4, 4].
    Fips204,
    /// The specification's lopsided key: a wider s1 on [-15, 15] and a narrower s2 on [-3, 3], each half a weighted sum
    /// of signs. The name has no link to the wide masks of share conversion.
    Wide,
}

/// FIPS 204's key with up to 40 signers. Both sets for this key have scales in the ratio 1 to 4 and one key test, so
/// a key serves both, and the set can follow the number of signers.
pub const FIPS_SMALL: Params = Params {
    id: 1,
    signers: 40,
    key: KeyDist::Fips204,
    scales: [5, 20],
    lifts: [196_608, 49_152],
    widths: [72_303, 11_447],
    caps: [181_888, 3_184_000_000],
    window: [1_341_888_974_713, 10_705_314_658_420],
    margin: 122,
    dithers: [Gaussian::plus(20, 715 << 44), Gaussian::plus(19, 925 << 41)],
};

/// FIPS 204's key with up to 128 signers.
pub const FIPS_LARGE: Params = Params {
    id: 2,
    signers: 128,
    key: KeyDist::Fips204,
    scales: [6, 24],
    lifts: [163_840, 40_960],
    widths: [121_404, 17_471],
    caps: [181_888, 3_184_000_000],
    window: [1_608_560_234_020, 10_207_528_307_714],
    margin: 122,
    dithers: [Gaussian::plus(20, 658 << 44), Gaussian::plus(19, 754 << 41)],
};

/// The lopsided key with up to 32 signers.
pub const WIDE_SMALL: Params = Params {
    id: 32,
    signers: 32,
    key: KeyDist::Wide,
    scales: [4, 20],
    lifts: [245_760, 49_152],
    widths: [64_610, 10_230],
    caps: [205_062, 2_441_406_250],
    window: [1_101_273_326_709, 11_154_463_868_027],
    margin: 122,
    dithers: [Gaussian::plus(20, 715 << 44), Gaussian::plus(19, 925 << 41)],
};

/// The lopsided key with up to 128 signers. Its key test differs from the small set's, so such a key keeps its set.
pub const WIDE_LARGE: Params = Params {
    id: 128,
    signers: 128,
    key: KeyDist::Wide,
    scales: [5, 30],
    lifts: [196_608, 32_768],
    widths: [101_400, 18_780],
    caps: [250_040, 3_600_000_000],
    window: [1_516_013_002_906, 10_380_283_139_127],
    margin: 122,
    dithers: [Gaussian::plus(20, 508 << 44), Gaussian::plus(19, 830 << 41)],
};

/// The sets that named gives, the smaller first for each distribution of the key. It holds no narrow set.
pub const PARAM_SETS: [Params; 4] = [FIPS_SMALL, FIPS_LARGE, WIDE_SMALL, WIDE_LARGE];

/// The smaller set for FIPS 204's key that serves this many signers. A lopsided key gets None, since it keeps the set under
/// which it was made.
pub fn for_signers(key: KeyDist, signers: usize) -> Option<Params> {
    let (mut found, mut i) = (None, PARAM_SETS.len());
    while i > 0 {
        i -= 1;
        let set = PARAM_SETS[i];
        if set.key == key && key == KeyDist::Fips204 && signers <= set.signers as usize {
            found = Some(set);
        }
    }
    found
}

/// FIPS 204's key with narrower dithers and up to 70 signers. The narrow sets rest on a proof that decides the outcome
/// when w opens, so neither named nor for_signers gives them.
pub const FIPS_SMALL_NARROW: Params = Params {
    id: 3,
    signers: 70,
    key: KeyDist::Fips204,
    scales: [5, 20],
    lifts: [196_608, 49_152],
    widths: [59_657, 11_640],
    caps: [181_888, 3_184_000_000],
    window: [1_341_888_974_713, 10_705_314_658_420],
    margin: 122,
    dithers: [Gaussian::plus(20, 661 << 43), Gaussian::plus(19, 651 << 41)],
};

/// FIPS 204's key with narrower dithers and up to 128 signers.
pub const FIPS_LARGE_NARROW: Params = Params {
    id: 4,
    signers: 128,
    key: KeyDist::Fips204,
    scales: [6, 24],
    lifts: [163_840, 40_960],
    widths: [103_884, 13_503],
    caps: [181_888, 3_184_000_000],
    window: [1_608_560_234_020, 10_207_528_307_714],
    margin: 122,
    dithers: [Gaussian::plus(20, 527 << 44), Gaussian::plus(19, 509 << 41)],
};

/// The smaller narrow set that serves this many signers.
pub fn narrow_for_signers(signers: usize) -> Option<Params> {
    if signers <= FIPS_SMALL_NARROW.signers as usize {
        Some(FIPS_SMALL_NARROW)
    } else if signers <= FIPS_LARGE_NARROW.signers as usize {
        Some(FIPS_LARGE_NARROW)
    } else {
        None
    }
}

#[cfg(test)]
mod tests;
