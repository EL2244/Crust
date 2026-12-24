//! The public side of the rejection test, and the test on a block's noise bounds.
//!
//! The parties open v = theta + E + r modulo p^4 (scaled), where r is a mask whose top five bits place it in one of 32
//! cells. The value v falls in one of 32 ranges. The attempt passes exactly if the range less the cell lies in a window.
use graupel_fhe::ATTEMPTS;

/// The plaintext prime p.
pub const P: u64 = 769;
/// The modulus p^4 of the statistic v.
pub const P4: u64 = P * P * P * P;
/// The weights p^0 to p^3 of the digits of v.
pub const POWERS: [u64; 4] = [1, P, P * P, P * P * P];
/// The cells of the mask, and the ranges of v.
pub const CELLS: usize = 32;
/// The constant term of E, which puts the lower edge of the window on the edge of a range.
pub const EXPONENTIAL_OFFSET: u64 = 7_661_000_000;

/// Whether the window admits a range that lies j above the mask's cell.
fn window(j: usize) -> bool {
    5 <= j && j <= 25
}

/// The range of a value below p^4.
pub fn range(v: u64) -> usize {
    (CELLS as u64 * (v / POWERS[3]) / P) as usize
}

/// Entry i says that the window refuses an attempt whose mask lies in cell i, if the opened value is v.
pub fn refused_cells(v: u64) -> [bool; CELLS] {
    let (range, mut refused) = (range(v), [false; CELLS]);
    for cell in 0..CELLS {
        refused[cell] = !window((range + CELLS - cell) % CELLS);
    }
    refused
}

/// An attempt has fourteen noise bounds: on the product u of nonce and key, on E + r, on the one-hot cell, and on the
/// eleven polynomials of the nonce. Each is a fraction of the modulus, as a binary64 number in eight bytes.
const BOUNDS: usize = 14;
const BYTES: usize = 8 * BOUNDS;
/// The bytes of a block's bounds.
pub const BOUND_BYTES: usize = BYTES * ATTEMPTS;

/// The thresholds 2^-104.3, 2^-120.5 and 2^-123 on the first three bounds, each as the bits of the largest binary64
/// number that keeps it. The bits of a negative, infinite or undefined bound lie above each threshold.
const THRESHOLDS: [u64; 3] = [0x3969_fdf8_bcce_533d, 0x3866_a09e_667f_3bcc, 0x3840_0000_0000_0000];
/// The nonce keeps 2^-121.5 in norm: each bound is rounded up to a multiple of 2^-170, and the squares of the multiples
/// sum to 2^97 at most.
const STEP: u64 = 170;
const SQUARES: u64 = 97;

fn bits(bounds: &[u8], at: usize) -> u64 {
    let mut word = [0; 8];
    word.copy_from_slice(&bounds[at..at + 8]);
    u64::from_le_bytes(word)
}

/// The count of steps of 2^-170 in a bound, rounded up, for a bound under the second threshold.
fn steps(bits: u64) -> u64 {
    let exponent = bits >> 52;
    let whole = if exponent > 0 { bits % (1 << 52) + (1 << 52) } else { bits };
    let shift = 1075 - STEP - if exponent > 1 { exponent } else { 1 };
    if shift < 64 {
        (whole + (1 << shift) - 1) >> shift
    } else if whole > 0 {
        1
    } else {
        0
    }
}

/// Whether each bound of one attempt keeps its threshold. A polynomial of the nonce first takes the second one.
fn under_thresholds(bounds: &[u8], at: usize) -> bool {
    let mut i = 0;
    while i < BOUNDS && bits(bounds, at + 8 * i) <= THRESHOLDS[if i < 3 { i } else { 1 }] {
        i += 1;
    }
    i == BOUNDS
}

fn squares(bounds: &[u8], at: usize) -> u128 {
    let mut sum = 0;
    for i in 3..BOUNDS {
        let steps = steps(bits(bounds, at + 8 * i)) as u128;
        sum += steps * steps;
    }
    sum
}

/// Whether the noise of a block is small enough for the flooding noise to hide it. The test runs on integers.
pub fn bounds_pass(bounds: &[u8]) -> bool {
    if bounds.len() != BOUND_BYTES {
        return false;
    }
    let mut k = 0;
    while k < ATTEMPTS && under_thresholds(bounds, BYTES * k) && squares(bounds, BYTES * k) <= 1 << SQUARES {
        k += 1;
    }
    k == ATTEMPTS
}
