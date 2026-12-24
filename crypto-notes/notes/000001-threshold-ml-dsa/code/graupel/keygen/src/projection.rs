//! The matrix Pi of rounds 25 and 26, and the tests K1 to K3 on the lengths that it projects.
//!
//! Pi has 512 rows with entries 0 (chance 1/2), 1 and -1. A short projection shows a short vector, and a wide mask
//! hides what it projects.
use graupel::hash::Digest;
use moulin_core::field::{F3, Fp, P};
use zeroize::Zeroizing;

use crate::draws::places::{GAMMA, GROUPS, LONG_GROUPS, MAIN, PROJECTION};
use crate::hash::projection_row;
use crate::upload::GAMMA_WEIGHT;

/// The groups with the tie, which comes last.
pub const ALL_GROUPS: usize = GROUPS + 1;
/// The weight of the tie's high masks.
pub const HIGH: i128 = 1 << 16;
/// The weights round(w) on a, and the value taken from place 0, in the vector u that K3 tests.
const ROUNDED_WEIGHT: [i64; 2] = [207, 8];
const CENTRE: i64 = 116_906;

/// The bits of an uploader's value in a group, with its sign.
pub const fn width(group: usize) -> u32 {
    if group < LONG_GROUPS {
        16
    } else if group < GROUPS {
        22
    } else {
        38
    }
}

/// The square of the bound bd of a group.
const fn bound_squared(group: usize) -> u128 {
    if group < LONG_GROUPS {
        42_193 * 42_193
    } else if group < GROUPS {
        2_665_511 * 2_665_511
    } else {
        1 << 75
    }
}

/// The entry x (1 - 2y) for the two low bits x and y of a code.
const fn entry(code: u8) -> i16 {
    (code & 1) as i16 * (1 - (code & 2) as i16)
}

/// x mod P for a secret x of size below 2^60. A multiple of P makes it positive.
pub fn signed(x: i64) -> Fp {
    Fp::reduce((x as u64).wrapping_add(P << 17))
}

/// The matrix, four entries to a byte.
pub struct Projection {
    /// Row after row, as the streams give them.
    rows: Vec<u8>,
    /// For each four rows in turn, a byte for each column.
    columns: Vec<u8>,
}

impl Projection {
    /// The matrix of the coin omega_2.
    pub fn new(sid: &Digest, coin: &[Fp]) -> Self {
        let (mut rows, mut columns) = (Vec::with_capacity(PROJECTION * MAIN / 4), vec![0; PROJECTION * MAIN / 4]);
        for k in 0..PROJECTION {
            let row = projection_row(sid, coin, k, MAIN / 4);
            for i in 0..MAIN {
                columns[k / 4 * MAIN + i] |= (row[i / 4] >> (2 * (i % 4)) & 3) << (2 * (k % 4));
            }
            rows.extend_from_slice(&row);
        }
        Self { rows, columns }
    }

    /// The first count entries of row k.
    fn row(&self, k: usize, count: usize) -> Vec<i16> {
        let mut out = Vec::with_capacity(count);
        for i in 0..count {
            out.push(entry(self.rows[k * MAIN / 4 + i / 4] >> (2 * (i % 4))));
        }
        out
    }

    /// Pi times each group's errors, which lie in a row, group after group. No error reaches 2^13, so a sum of 61,440
    /// stays below 2^29.
    pub fn of_errors(&self, errors: &[i16]) -> Vec<i128> {
        let groups = errors.len() / MAIN;
        let mut out = vec![0; groups * PROJECTION];
        for k in 0..PROJECTION {
            let row = self.row(k, MAIN);
            for b in 0..groups {
                let (group, mut sum) = (&errors[b * MAIN..(b + 1) * MAIN], 0i32);
                for i in 0..MAIN {
                    sum = sum.wrapping_add((row[i] as i32).wrapping_mul(group[i] as i32));
                }
                out[b * PROJECTION + k] = sum as i128;
            }
        }
        out
    }

    /// Pi times a vector of integers, each below 2^100 in size.
    pub fn of_integers(&self, x: &[i128]) -> Vec<i128> {
        let mut out = Vec::with_capacity(PROJECTION);
        for k in 0..PROJECTION {
            let (row, mut sum) = (self.row(k, x.len()), 0i128);
            for i in 0..x.len() {
                sum = sum.wrapping_add((row[i] as i128).wrapping_mul(x[i]));
            }
            out.push(sum);
        }
        out
    }

    /// Pi times a vector of values mod P. A value is below 2^44, so a sum of 61,440 stays below 2^60.
    pub fn of_values(&self, x: &[Fp]) -> Vec<Fp> {
        let mut out = Vec::with_capacity(PROJECTION);
        for k in 0..PROJECTION {
            let (row, mut sum) = (self.row(k, x.len()), 0i64);
            for i in 0..x.len() {
                sum = sum.wrapping_add((row[i] as i64).wrapping_mul(x[i].value() as i64));
            }
            out.push(signed(sum));
        }
        out
    }

    /// The first count values of the transpose times a public vector of 512 values below 2^44, as integers. A table
    /// of the signed sums of four values serves four rows at once.
    pub fn transposed(&self, beta: &[u64], count: usize) -> Vec<i64> {
        let mut out = vec![0i64; count];
        for four in 0..PROJECTION / 4 {
            let mut sums = [0i64; 256];
            for code in 0..256 {
                for k in 0..4 {
                    sums[code] += entry((code >> (2 * k)) as u8) as i64 * beta[4 * four + k] as i64;
                }
            }
            let column = &self.columns[four * MAIN..four * MAIN + count];
            for i in 0..count {
                out[i] = out[i].wrapping_add(sums[column[i] as usize]);
            }
        }
        out
    }

    /// The same for a vector over the field of MAC keys.
    pub fn transposed_wide(&self, beta: &[F3], count: usize) -> Vec<F3> {
        let mut out = vec![F3::ZERO; count];
        for l in 0..3 {
            let sums = self.transposed(&coordinate(beta, l), count);
            for i in 0..count {
                out[i].0[l] = Fp::from_i64(sums[i]);
            }
        }
        out
    }
}

/// Coordinate l of each element.
fn coordinate(x: &[F3], l: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(x.len());
    for i in 0..x.len() {
        out.push(x[i].0[l].value());
    }
    out
}

/// The tie's vector 2^24 gamma - W a. Each term is below 2^100 in size, so nothing wraps.
pub fn tie(gamma: &[i64], a: &[i64]) -> Vec<i128> {
    let mut out = Vec::with_capacity(GAMMA);
    for k in 0..GAMMA {
        let weighted = GAMMA_WEIGHT[(k > 0) as usize].wrapping_mul(a[k] as i128);
        out.push(((gamma[k] as i128) << 24).wrapping_sub(weighted));
    }
    out
}

/// An uploader's projections plus its masks, each raised by half its range, or nothing if a value leaves its width.
/// The masks end with both limbs of the tie's. Sums are below 2^110 in size and masks below 2^46, so nothing wraps.
pub fn masked(sums: &[i128], masks: &[i64]) -> Option<Zeroizing<Vec<u64>>> {
    let (mut raised, mut over) = (Zeroizing::new(Vec::with_capacity(sums.len())), 0);
    for i in 0..sums.len() {
        let high =
            if i >= GROUPS * PROJECTION { HIGH.wrapping_mul(masks[i + PROJECTION] as i128) } else { 0 };
        let bits = width(i / PROJECTION);
        let value = sums[i].wrapping_add(masks[i] as i128).wrapping_add(high).wrapping_add(1 << (bits - 1));
        over |= value >> bits;
        raised.push(value as u64);
    }
    ct::open(over == 0).then_some(raised)
}

/// The weight round(w) on value k of a in the vector u = Gamma - round(w) a - (116,906, 0, ..., 0).
pub fn rounded_weight(k: usize) -> Fp {
    Fp::from_i64(ROUNDED_WEIGHT[(k > 0) as usize])
}

/// The value that u takes from place 0.
pub fn centre() -> Fp {
    Fp::from_i64(CENTRE)
}

/// Whether 128 times the squared norm is at most 88 T times the squared bound. Each value is below 2^50 in size.
fn short(x: &[i128], uploaders: usize, squared: u128) -> bool {
    let mut sum = 0;
    for i in 0..x.len() {
        sum += (x[i] * x[i]) as u128;
    }
    128 * sum <= 88 * uploaders as u128 * squared
}

/// The centred values.
fn centred(x: &[Fp]) -> Vec<i128> {
    let mut out = Vec::with_capacity(x.len());
    for i in 0..x.len() {
        out.push(x[i].centred() as i128);
    }
    out
}

/// K1: the summed projections of each of the 55 groups are short.
pub fn groups_short(projected: &[i128], uploaders: usize) -> bool {
    let mut all = true;
    for b in 0..ALL_GROUPS {
        all = all && short(&projected[b * PROJECTION..(b + 1) * PROJECTION], uploaders, bound_squared(b));
    }
    all
}

/// K2: the masked projection of the masks m is short.
pub fn masks_short(opened: &[Fp], uploaders: usize) -> bool {
    short(&centred(opened), uploaders, 1 << 63)
}

/// K3: the masked projection of u is short.
pub fn gamma_near(opened: &[Fp], uploaders: usize) -> bool {
    short(&centred(opened), uploaders, 1 << 69)
}

#[cfg(test)]
mod tests;
