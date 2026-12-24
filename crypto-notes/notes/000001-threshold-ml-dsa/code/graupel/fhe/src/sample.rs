//! Read-outs as public linear maps of the opening key, for protocols that hold the key in other fields than
//! Z_Q.
//!
//! Write ok_0 to ok_59 for the rows of the opening key, which are polynomials in X. A read-out of a phase is
//! linear in these rows, with public coefficients. It is a module-LWE sample modulo Q, which can be rounded to
//! another modulus. All values here are public.
use crate::evaluator::{Block, Evaluator};
use crate::generator::{ATTEMPTS, POLYS, nonce_place};
use crate::kernel::{ROW, invm, mulm, product};
use crate::nonce::{NonceReader, read_out};
use crate::opening::public::PublicLimb;
use crate::opening::{Ciphertext, DEGREE, LIMBS, PRIMES, scatter};
use crate::plaintext::{self, ROWS};
use crate::weights::inverse_matrices;

/// The map from the opening key to beta + the sum over l of alpha_l ok_l, in Z_Q[X]/(X^256 + 1).
pub struct Sample {
    /// The 256 coefficients of beta as residues, limb after limb.
    pub beta: Vec<u32>,
    /// The coefficients of alpha_0 to alpha_59 as residues, limb after limb.
    pub alpha: Vec<u32>,
}

/// The map from the opening key to constant + <weights, ok> in Z_Q, over all 15,360 coefficients of the key.
pub struct ScalarSample {
    /// The constant modulo each prime.
    pub constant: Vec<u32>,
    /// The weights as residues, limb after limb.
    pub weights: Vec<u32>,
}

/// Each row from its slots to its coefficients, times k.
fn rows_to_coefficients(limb: &PublicLimb, from: &[u32], to: &mut [u32], k: u64) {
    for r in 0..DEGREE / ROW {
        scatter(&mut to[r * ROW..(r + 1) * ROW], &from[r * ROW..(r + 1) * ROW], &limb.row_order);
        limb.row.intt(&mut to[r * ROW..(r + 1) * ROW], k);
    }
}

/// The polynomials alpha_l for the map that sends ok to the sum over rows r of slots of g[r] ok[r], modulo
/// one prime. The value of ok on row r is the sum over l of b(r, l) ok_l, for the values b of the basis
/// elements. The matrix b is symmetric, so alpha is the image of g under the forward transform of the odd
/// part.
fn transposed(limb: &PublicLimb, g: &[u32], alpha: &mut [u32]) {
    let (mut own, mut common) = (vec![0; DEGREE], vec![0; DEGREE]);
    rows_to_coefficients(limb, g, &mut own, invm(limb.row.r(), limb.row.p()));
    limb.whole.ntt(&mut own);
    limb.to_common_order(&own, &mut common);
    rows_to_coefficients(limb, &common, alpha, 1);
}

/// The key has equal values on the four rows r, r + 60, r + 120 and r + 180, so their weighted sum meets it once.
fn folded(limb: &PublicLimb, c1: &[u32], weights: &[u64]) -> Vec<u32> {
    let (mut g, part) = (vec![0; DEGREE], ROWS / 4);
    for r in 0..part {
        let four = [weights[r], weights[r + part], weights[r + 2 * part], weights[r + 3 * part]];
        limb.row.lincomb_strided(&mut g[r * ROW..(r + 1) * ROW], &c1[r * ROW..], DEGREE, &four);
    }
    g
}

/// The read-out of polynomial j of the nonce of attempt k, on these tables.
fn sample_on(limbs: &[PublicLimb], reader: &NonceReader, nonces: &[u32], k: usize, j: usize) -> Sample {
    assert!(k < ATTEMPTS && j < POLYS);
    let (mut beta, mut alpha) = (vec![0; LIMBS * ROW], vec![0; LIMBS * DEGREE]);
    let (first, size) = (2 * nonce_place(k, j).ciphertext * LIMBS, plaintext::DEGREE);
    for i in 0..LIMBS {
        let (limb, weights) = (&limbs[i], reader.weights(i, POLYS * k + j));
        let (c0, c1) = ((first + i) * size, (first + LIMBS + i) * size);
        read_out(limb, &nonces[c0..c0 + size], weights, &mut beta[i * ROW..(i + 1) * ROW]);
        let g = folded(limb, &nonces[c1..c1 + size], weights);
        transposed(limb, &g, &mut alpha[i * DEGREE..(i + 1) * DEGREE]);
    }
    Sample { beta, alpha }
}

impl NonceReader {
    /// As [Evaluator::nonce_sample], on the portable kernel, for the ciphertexts that [NonceReader::shares] reads.
    pub fn sample(&self, ciphertexts: &[u32], k: usize, j: usize) -> Sample {
        sample_on(&self.limbs, self, ciphertexts, k, j)
    }
}

/// The weights on the 60 rows of slots that give row 0 of the coefficients of an element of the small ring.
fn first_row_weights(p: u64) -> Vec<u64> {
    let [_, zeta7, zeta11] = inverse_matrices(p);
    (0..DEGREE / ROW).map(|at| mulm(zeta7[at / 10], zeta11[at % 10], p)).collect()
}

impl Evaluator {
    /// The read-out of polynomial j of the nonce of attempt k. At the opening key it gives the sum of all
    /// parties' values of [Evaluator::nonce_shares] for that polynomial.
    pub fn nonce_sample(&self, block: &Block, k: usize, j: usize) -> Sample {
        sample_on(&self.public.0, &self.nonces, &block.nonces, k, j)
    }

    /// The coefficient of X^0 in row 0 of the phase of a ciphertext, such as a statistic or a reject bit.
    pub fn scalar_sample(&self, ct: &Ciphertext) -> ScalarSample {
        let (mut constant, mut weights) = (vec![], vec![0; LIMBS * DEGREE]);
        for (i, weights) in weights.chunks_mut(DEGREE).enumerate() {
            let (limb, first, mut row) = (&self.public.0[i], first_row_weights(PRIMES[i]), [0; ROW]);
            read_out(limb, &ct.c0[i * DEGREE..(i + 1) * DEGREE], &first, &mut row);
            constant.push(row[0]);
            let mut g = ct.c1[i * DEGREE..(i + 1) * DEGREE].to_vec();
            for (g, &weight) in g.chunks_mut(ROW).zip(&first) {
                limb.row.smul(g, weight);
            }
            transposed(limb, &g, weights);
            // The constant coefficient of a(X) b(X) is the inner product of a(X^-1) with b.
            for alpha in weights.chunks_mut(ROW) {
                let constant = alpha[0];
                alpha[1..].reverse();
                limb.row.smul(alpha, PRIMES[i] - 1);
                alpha[0] = constant;
            }
        }
        ScalarSample { constant, weights }
    }
}

/// The nearest integers to m x / Q, modulo m, for the values x in [0, Q) of six limbs of residues and m below
/// 2^110.
///
/// With y_i = x (Q/p_i)^-1 modulo p_i, the quotient m x / Q is the sum of y_i m / p_i modulo m. Each m / p_i
/// is cut at 256 bits after the point, so the sum errs by less than 2^-225. Since Q is odd, m x / Q lies at
/// least 1/(2 Q) from each half-integer, and the rounding is exact.
pub fn round_to(residues: &[u32], m: u128) -> Vec<u128> {
    assert!(0 < m && m < 1 << 110 && residues.len().is_multiple_of(LIMBS));
    let count = residues.len() / LIMBS;
    let constants = PRIMES.map(|p| {
        let (mut fraction, mut rest) = ([0; 4], m % p as u128);
        for word in fraction.iter_mut().rev() {
            (*word, rest) = ((rest << 64) / p as u128, (rest << 64) % p as u128);
        }
        let inverse = invm(product(PRIMES.into_iter().filter(|&other| other != p), p), p);
        (inverse, m / p as u128, fraction)
    });
    let value = |j: usize| {
        let (mut whole, mut words) = (0, [0, 0, 0, 1 << 63]);
        for (i, (inverse, quotient, fraction)) in constants.iter().enumerate() {
            let y = u128::from(u64::from(residues[i * count + j]) * inverse % PRIMES[i]);
            whole += y * quotient;
            for (sum, word) in words.iter_mut().zip(fraction) {
                *sum += y * word;
            }
        }
        let carry = words.iter().fold(0, |carry, sum| (carry + sum) >> 64);
        (whole + carry) % m
    };
    (0..count).map(value).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::Rng;
    use num_bigint::BigUint;

    #[test]
    fn rounding_follows_long_arithmetic() {
        let (q, mut r): (BigUint, _) = (PRIMES.iter().map(|&p| BigUint::from(p)).product(), Rng(8));
        for m in [
            2,
            8_380_417 * 4_398_046_504_961,
            8_380_417 * 4_398_046_504_961 * 8_796_093_008_897,
            (1 << 110) - 1,
        ] {
            // Both sides of a half-integer, the ends of the range, and random values, most of them below Q/4.
            let edge = |k: u128| (&q * (2 * k + 1)) / (2 * m);
            let mut x = Vec::from_iter([0, m / 3, m - 1].into_iter().flat_map(|k| [edge(k), edge(k) + 1u32]));
            x.extend([BigUint::from(0u32), &q - 1u32]);
            x.extend((0..200).map(|_| (&q * r.word() * r.word() * r.word()) >> 192));
            let residues = PRIMES.iter().flat_map(|&p| x.iter().map(move |x| u32::try_from(x % p).unwrap()));
            let found = round_to(&Vec::from_iter(residues), m);
            let due = |x: &BigUint| u128::try_from((x * m * 2u32 + &q) / (&q * 2u32) % m).unwrap();
            assert_eq!(found, Vec::from_iter(x.iter().map(due)));
            assert_ne!(found[0], found[1], "control: neighbours across an edge round apart");
        }
    }
}
