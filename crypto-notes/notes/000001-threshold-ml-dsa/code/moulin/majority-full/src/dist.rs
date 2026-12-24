//! Constants of the nonce distribution (section 4.1 of the signing layer) and of the noise and mask (section
//! 5), kept apart so that another distribution of the same shape can replace them.
//!
//! A coordinate takes `SIGNS` signs sg and `BITS` bits, and its entry is <M, sg>/2 + (<V, sg>/2) times the
//! number of ones among the bits. A block mixes its entries by the Hadamard matrix H_44 ⊗ H_256, and each
//! coordinate then takes one more sign. An attempt's noise E compares twelve numbers with thresholds and adds
//! bits of small weight, and its mask r is the first good one of two candidates.

/// The signs and bits of a coordinate, and the two weight rows `M` and `V` of its entry.
pub const SIGNS: usize = 14;
pub const BITS: usize = 7;
pub const M: [i64; SIGNS] =
    [3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430];
pub const V: [i64; SIGNS] = [102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440];

/// The coordinates of a block and of an attempt, and the attempts of a block.
pub const BLOCK: usize = crate::hadamard::ORDER;
pub const COORDINATES: usize = 2_816;
pub const ATTEMPTS: usize = BLOCK / COORDINATES;

/// The most attempts in a batch.
pub const MOST_ATTEMPTS: usize = 32;

/// The number of values U_i that the noise E compares with thresholds, and the bits of each.
pub const NUMBERS: usize = 12;
pub const NUMBER_BITS: usize = 46;

/// The noise E sums 2^e times the bit U_i < th over these rows (i, th, e), in this order. U_11 appears twice,
/// with two thresholds.
#[rustfmt::skip]
pub const THRESHOLDS: [(usize, u64, u32); 13] = [
    (0, 35_171_044_321_101, 31), (1, 35_157_716_557_195, 32), (2, 35_131_061_056_156, 33), (3, 35_077_750_268_263, 34),
    (4, 34_971_130_405_929, 35), (5, 34_757_904_388_039, 36), (6, 34_331_561_979_729, 37), (7, 33_479_753_327_689, 38),
    (8, 31_783_118_078_596, 39), (9, 28_444_844_837_152, 40), (10, 22_182_373_592_940, 41), (11, 14_379_542_418_763, 42),
    (11, 2_514_429_550_063, 42),
];

/// The low bits of the noise E, which form the four 31-bit numbers V_0 to V_3: bit j has weight 2^(j mod
/// NOISE_PERIOD).
pub const NOISE_BITS: usize = 124;
pub const NOISE_PERIOD: usize = 31;

/// An attempt's mask candidates and their bits; the cells of the mask r, of 2^CELL_LOG values each; and the
/// top bits that identify a cell.
pub const CANDIDATES: usize = 2;
pub const CANDIDATE_BITS: usize = 44;
pub const CELL_LOG: u32 = 37;
pub const CELLS: usize = 120;
pub const TOP_BITS: usize = CANDIDATE_BITS - CELL_LOG as usize;
