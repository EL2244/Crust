//! The constants of the generator: the step maps and their polynomials, the signs, the mixer's first step,
//! the weights of the exponential noise and the mask, and the places of each attempt among the slots.
//!
//! The generator turns uniform residues modulo p = 769 into a near-Gaussian integer vector. Two odd step maps
//! send a residue to a small integer. Their values are chosen so that the Hermite coefficients of low order
//! of a sum of two values of each map are near those of a normal distribution. A matrix with entries 1 and -1
//! mixes 20,480 such sums, and random signs follow. The circuit and the model both read this module.
use crate::kernel::{entry, invm, mulm, powm};
use crate::plaintext::{FULL, P, P4, centred, inverse_p4, mul_p4};
use std::array::from_fn;

/// The attempts of one block. Seven nonces of 2,816 values fit the 20,480 outputs of the mixer.
pub const ATTEMPTS: usize = 7;
/// The polynomials of one nonce: five that mask c s1 and six that mask c s2.
pub const POLYS: usize = 11;
/// The nonce x is read out as the fraction k x / p^4, with the first scale k on its first five polynomials
/// and the second on the others. For the modulus q of ML-DSA, q k x / p^4 is the real centre around which the
/// parties round the signing nonce.
pub const NONCE_SCALE: [u64; 2] = [RATIO as u64 * 32_876, 32_876];
/// The ratio of the two scales. It is also the weight of the last six polynomials in u = x1 s1* + 6 x2 s2*.
pub const RATIO: i64 = 6;
/// The circuit encrypts this multiple of u.
pub const PRODUCT_WEIGHT: i64 = 40;
/// The sum of the weights of the mask's bits times the inverse of 2 modulo p^4. A bit is (1 - sign)/2, and
/// the circuit leaves this constant part of the mask out.
pub const MASK_OFFSET: u64 = 349_665_143_377;

/// The cells of a step map beyond its cell of zeros.
pub const CELLS: usize = 15;

/// An odd function on the residues from -384 to 384. It is 0 up to size 16, and then takes one value on each
/// of 15 cells of these widths.
pub struct StepMap {
    widths: [i64; CELLS],
    values: [i64; CELLS],
}

/// The two step maps.
pub const STEP_MAPS: [StepMap; 2] = [
    StepMap {
        widths: [36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16],
        values: [14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137],
    },
    StepMap {
        widths: [40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16],
        values: [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140],
    },
];

/// A power series in d modulo d^4, with coefficients modulo p^4.
type Series = [u64; 4];

fn series_product(a: Series, b: Series) -> Series {
    from_fn(|k| (0..=k).fold(0, |sum, i| (sum + mul_p4(a[i], b[k - i])) % P4))
}

fn series_inverse(v: Series) -> Series {
    let mut out = [inverse_p4(v[0]), 0, 0, 0];
    for k in 1..4 {
        let sum = (1..=k).fold(0, |sum, j| (sum + mul_p4(v[j], out[k - j])) % P4);
        out[k] = mul_p4(P4 - sum, out[0]);
    }
    out
}

/// The polynomial a at x + d.
fn series_at(a: &[u64], x: u64) -> Series {
    let mut sum = [0; 4];
    for &coefficient in a.iter().rev() {
        sum = series_product(sum, [x, 1, 0, 0]);
        sum[0] = (sum[0] + coefficient) % P4;
    }
    sum
}

impl StepMap {
    /// The number of the cell that holds a size from 0 to 384. The cell of zeros has the number 0.
    fn cell(&self, size: i64) -> usize {
        let (mut cell, mut edge) = (0, 16);
        while cell < CELLS && size > edge {
            edge += self.widths[cell];
            cell += 1;
        }
        cell
    }

    /// The value on the cell with this signed number.
    fn value_on(&self, cell: i64) -> i64 {
        if cell == 0 { 0 } else { cell.signum() * self.values[cell.unsigned_abs() as usize - 1] }
    }

    /// The value of the map at a residue below p.
    pub fn value(&self, residue: u64) -> i64 {
        let v = centred(residue, P);
        self.value_on(v.signum() * self.cell(v.abs()) as i64)
    }

    /// The odd polynomial modulo p, of degree 767 at most, that sends a residue to the signed number of its
    /// cell.
    pub fn cell_polynomial(&self) -> Vec<u64> {
        let squares: Vec<u64> = (1..=384).map(|a| a * a % P).collect();
        let values: Vec<u64> = (1..=384).map(|a| mulm(self.cell(a) as u64, invm(a as u64, P), P)).collect();
        interpolate(&squares, &values, P).into_iter().flat_map(|c| [0, c]).collect()
    }

    /// The polynomials that lift the map's value from the number of the cell.
    ///
    /// Let y be an integer modulo p^4 that equals a signed cell number s modulo p, with unknown higher
    /// digits. Put z = y^2, and let w be y times the product of z - s^2 over s from 1 to 15, so that p
    /// divides w. This gives a0 to a3, each with 16 coefficients, such that
    /// y a0(z) + w a1(z) + w^2 (y a2(z) + w a3(z)) is the map's value on cell s modulo p^4, whatever the
    /// higher digits are.
    ///
    /// Write y = s + d. The expansion in powers of w is found as in a long division: interpolate the constant
    /// terms of what remains at the 31 cells, subtract, and divide by w(s + d) as a series in d.
    pub fn lift_polynomials(&self) -> [Vec<u64>; 4] {
        let residue = |v: i64| v.rem_euclid(P4 as i64) as u64;
        let cells = -(CELLS as i64)..=CELLS as i64;
        let points: Vec<u64> = cells.clone().map(residue).collect();
        // d / w(s + d), for each cell s.
        let reciprocal = |&s: &u64| {
            let others = points.iter().filter(|&&other| other != s);
            series_inverse(
                others.fold([1, 0, 0, 0], |a, other| series_product(a, [(s + P4 - other) % P4, 1, 0, 0])),
            )
        };
        let reciprocals: Vec<Series> = points.iter().map(reciprocal).collect();
        let mut rest: Vec<Series> = cells.map(|s| [residue(self.value_on(s)), 0, 0, 0]).collect();
        from_fn(|j| {
            let constants: Vec<u64> = rest.iter().map(|r| r[0]).collect();
            let a = interpolate(&points, &constants, P4);
            for i in 0..points.len() {
                let near = series_at(&a, points[i]);
                let gap = |k: usize| (rest[i][k] + P4 - near[k]) % P4;
                rest[i] = series_product([gap(1), gap(2), gap(3), 0], reciprocals[i]);
            }
            // The map and w are odd, so the terms are odd and even in turn, as far as p^(4 - j) sees them.
            assert!(a.iter().skip(j % 2).step_by(2).all(|&x| x % P.pow(FULL - j as u32) == 0));
            a.into_iter().skip(1 - j % 2).step_by(2).chain([0]).take(16).collect()
        })
    }
}

/// The coefficients of the polynomial through the points, modulo p or p^4, by Newton's divided differences.
fn interpolate(xs: &[u64], ys: &[u64], m: u64) -> Vec<u64> {
    let (n, mut differences) = (xs.len(), ys.to_vec());
    let small: Vec<u64> = (0..P).map(|a| invm(a, P)).collect();
    let inverse = |a: u64| if m == P { small[a as usize] } else { inverse_p4(a) };
    for j in 1..n {
        for i in (j..n).rev() {
            let gap = (differences[i] + m - differences[i - 1]) % m;
            differences[i] = mulm(gap, inverse((xs[i] + m - xs[i - j]) % m), m);
        }
    }
    let mut c = vec![0; n];
    for i in (0..n).rev() {
        for k in (1..n).rev() {
            c[k] = (c[k - 1] + m - mulm(c[k], xs[i], m)) % m;
        }
        c[0] = (m - mulm(c[0], xs[i], m) + differences[i]) % m;
    }
    c
}

/// A fourth root of unity modulo p.
pub const IOTA: u64 = 707;

/// The quarter of [0, 384] that holds a size.
fn quarter(size: u64) -> u64 {
    size.saturating_sub(1) / 96
}

/// The two signs of a residue, from the two bits of the quarter that holds its size.
pub fn signs(residue: u64) -> [i64; 2] {
    let quarter = quarter(centred(residue, P).unsigned_abs()) as i64;
    [1 - 2 * (quarter >> 1), 1 - 2 * (quarter & 1)]
}

/// The polynomial modulo p, of degree 384, that sends the square of a residue to iota to the power of its
/// quarter.
pub fn quarter_polynomial() -> Vec<u64> {
    let squares: Vec<u64> = (0..=384).map(|a| a * a % P).collect();
    let values: Vec<u64> = (0..=384).map(|a| powm(IOTA, quarter(a), P)).collect();
    interpolate(&squares, &values, P)
}

/// A Golay complementary pair of length ten: the periodic autocorrelations of the two sequences cancel.
const GOLAY_PAIR: [[i64; 10]; 2] = [[1, 1, -1, 1, -1, 1, -1, -1, 1, 1], [1, 1, -1, 1, 1, 1, 1, 1, -1, -1]];

/// The sign with which an input wire, shifted over the ten places, enters an output wire in the mixer's first
/// step. With the circulant matrices A and B of the pair, that step is y0 = A x0 + B x1 and
/// y1 = -B^T x0 + A^T x1.
pub fn mixer_sign(to: usize, from: usize, shift: usize) -> i64 {
    match (to, from) {
        (0, _) => GOLAY_PAIR[from][shift],
        (_, 0) => -GOLAY_PAIR[1][(10 - shift) % 10],
        _ => GOLAY_PAIR[0][(10 - shift) % 10],
    }
}

/// 5^k modulo 512.
pub fn five(k: usize) -> usize {
    powm(5, k as u64, 512) as usize
}

/// The entry of a row that holds the slot with index a. X takes the value psi^(5^a) at the indices below 128,
/// and psi^-(5^(a - 128)) at the others, so X -> X^5 rotates both cycles by one.
pub fn slot_of(a: usize) -> usize {
    entry(if a < 128 { five(a) } else { 512 - five(a - 128) })
}

/// The index that lies step places after a on its cycle of 128.
pub fn on_cycle(a: usize, step: usize) -> usize {
    a / 128 * 128 + (a + step) % 128
}

/// Where a polynomial of a nonce lies. The mixer's four output wires are the two coordinates of the slots of
/// two ciphertexts, on the 20 places of coset 0.
#[derive(Clone, Copy)]
pub struct NoncePlace {
    pub ciphertext: usize,
    pub place: usize,
    pub coordinate: usize,
}

/// The place of polynomial j of attempt k. Attempt 6 takes what the others leave, apart from three places of
/// the last wire, whose signs give the bits of all masks.
pub fn nonce_place(k: usize, j: usize) -> NoncePlace {
    const LAST: [(usize, usize, usize); POLYS] = [
        (0, 5, 1),
        (0, 11, 1),
        (0, 17, 1),
        (0, 18, 0),
        (0, 18, 1),
        (0, 19, 0),
        (0, 19, 1),
        (1, 18, 0),
        (1, 18, 1),
        (1, 19, 0),
        (1, 19, 1),
    ];
    let (ciphertext, place, coordinate) = if k < 6 { (k / 3, 6 * (k % 3) + j / 2, j % 2) } else { LAST[j] };
    NoncePlace { ciphertext, place, coordinate }
}

/// The bits of a mask, the highest first.
pub const MASK_BITS: usize = 12;

/// The weight of bit i of a mask, which is p^4 / 2^(i + 1), rounded.
pub fn bit_weight(i: usize) -> u64 {
    (P4 + (1 << i)) >> (i + 1)
}

/// The place whose spare signs give the mask of attempt k.
pub fn mask_place(k: usize) -> usize {
    [5, 11, 17][k % 3]
}

/// The index a of bit i of that mask. The bit is (1 - s(a) s(a + 1))/2, for the signs s on a cycle of 128.
/// For the attempts 0 to 2 the top five bits lie at the ends of runs of 32, which the one-hot form needs. For
/// the others they lie two or four places on, and a rotation brings them back.
pub fn mask_bit(k: usize, i: usize) -> usize {
    on_cycle([31, 63, 95, 127, 159, 10, 42, 74, 106, 138, 170, 202][i], 2 * (k / 3))
}

/// The exponential noise is E = 17,365 U1^2 + 31,483 U2^2 + U3. U1 and U2 are sums of 223 and 123 *units*,
/// where a unit is one value of each step map. They are near-normal, and the two weighted squares have nearly
/// equal means, so their sum is nearly exponential. This lists the count and the weight of each square.
pub const SQUARES: [(usize, u64); 2] = [(223, 17_365), (123, 31_483)];
/// The units of the squares of attempt k start at this place, and go on ten places later.
pub const SQUARE_PLACES: [usize; ATTEMPTS] = [0, 2, 3, 4, 6, 8, 9];

/// U3 smooths E over the integers and over the spacing of the mask. It sums groups of units with these counts
/// and weights.
const SMOOTHING: [(usize, u64); 4] = [(40, 1), (40, 300), (40, 90_000), (99, 385_727)];
pub const SMOOTHING_TERMS: usize = 219;

/// The weight of unit i of U3.
pub fn smoothing_weight(mut i: usize) -> u64 {
    for (count, weight) in SMOOTHING {
        if i < count {
            return weight;
        }
        i -= count;
    }
    panic!("the smoothing term has 219 units")
}

/// The place and the index of unit i of U3 for attempt k.
pub fn smoothing_slot(k: usize, i: usize) -> (usize, usize) {
    let at = SMOOTHING_TERMS * k + i;
    ([5, 11, 17, 15, 1, 7][at / 256], at % 256)
}

#[cfg(test)]
mod tests;
