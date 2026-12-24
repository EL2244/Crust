//! What the circuit computes, in the clear.
//!
//! This module is the specification of the circuit's plaintexts. It works on plain integers, shares with the
//! circuit only the constants and the layout of the generator module, and serves tests and simulations.
//! Whoever holds the seed values that it takes knows every nonce.
//!
//! A slot is a triple (z, q, a) of a coset z < 3, a place q < 20 and an index a < 256. It holds an element of
//! the field F = F_769[theta]/(theta^2 - 7). The indices a < 128 and a >= 128 form two cycles under the
//! rotations.
use crate::circuit::{DERIVED_ROWS, OUTPUTS, ROTATIONS, SEED_ROWS, STEPS, STREAM_LEN, STREAMS};
use crate::generator::*;
use crate::kernel::ROW;
use crate::parallel::*;
use crate::plaintext::{DEGREE, ROWS};
use std::array::from_fn;
use std::ops::Range;

const P: u32 = 769;
const HALF: usize = ROW / 2;
/// The rows (z, q) of slots, and the slots (q, a) of one coset.
const SLOT_ROWS: usize = 60;
const COSET: usize = 20 * ROW;

/// An element of F by its two coordinates.
type Element = [u32; 2];
/// The two coordinates of the elements at the 256 slots of a row.
type SlotRow = [[u32; ROW]; 2];

fn times(x: Element, y: Element) -> Element {
    [(x[0] * y[0] + 7 * x[1] % P * y[1]) % P, (x[0] * y[1] + x[1] * y[0]) % P]
}

fn power(x: Element, e: u32) -> Element {
    let mut y = [1, 0];
    for bit in (0..32).rev() {
        y = times(y, y);
        if e >> bit & 1 == 1 {
            y = times(y, x);
        }
    }
    y
}

/// A root of unity of this order, which divides 197,120 = 512 * 5 * 7 * 11. The element 7 + theta generates
/// the multiplicative group of F, whose order is 3 * 197,120.
fn root(order: u32) -> Element {
    power([7, 1], 3 * (197_120 / order))
}

/// sums += c x. No sum in this module reaches 2^32, since each has at most 384 terms below 769^2.
fn add_times(sums: &mut [u32; ROW], c: u32, x: &[u32]) {
    for (sum, &x) in sums.iter_mut().zip(x) {
        *sum = sum.wrapping_add(c.wrapping_mul(x));
    }
}

/// The values of X on a row of slots. X takes the value e_a theta at the index a, so its even powers lie in
/// F_769.
struct Points {
    e: [u32; ROW],
    /// Entry k holds X^(2k) at each index.
    squares: Vec<[u32; ROW]>,
}

impl Points {
    fn new() -> Self {
        let exponent = |a: usize| if a < HALF { five(a) } else { 512 - five(a - HALF) };
        let x: [Element; ROW] = from_fn(|a| power(root(512), exponent(a) as u32));
        let squares = (0..HALF as u32).map(|k| x.map(|x| power(x, 2 * k)[0])).collect();
        Self { e: x.map(|x| x[1]), squares }
    }

    /// first(X) + factor theta second(X) at the slots of a row, for polynomials with coefficients below 769.
    fn evaluate(&self, first: &[u32], second: &[u32], factor: u32) -> SlotRow {
        // The even and odd parts of both polynomials, as polynomials in X^2.
        let mut sums = [[0; ROW]; 4];
        for (k, square) in self.squares.iter().enumerate() {
            let coefficients = [first[2 * k], first[2 * k + 1], second[2 * k], second[2 * k + 1]];
            for (sum, c) in sums.iter_mut().zip(coefficients) {
                add_times(sum, c, square);
            }
        }
        let part = |i: usize, a: usize| sums[i][a] % P;
        [
            from_fn(|a| (part(0, a) + 7 * factor % P * (self.e[a] * part(3, a) % P)) % P),
            from_fn(|a| (self.e[a] * part(1, a) + factor * part(2, a)) % P),
        ]
    }

    /// The values at the 60 rows of slots of an element of the main ring, given by its coefficients.
    fn slots(&self, basis: &[Vec<Element>], w: &[i64]) -> Vec<SlotRow> {
        let w: Vec<u32> = w.iter().map(|w| w.rem_euclid(P.into()) as u32).collect();
        let row = |basis: &Vec<Element>| {
            let mut sums = [[0; ROW]; 2];
            for (w, value) in w.chunks(ROW).zip(basis) {
                add_times(&mut sums[0], value[0], w);
                add_times(&mut sums[1], value[1], w);
            }
            self.evaluate(&sums[0].map(|x| x % P), &sums[1].map(|x| x % P), 1)
        };
        basis.iter().map(row).collect()
    }
}

/// For each row (z, q) of slots, the values there of the 240 basis elements of the main ring over Z[X].
fn basis() -> Vec<Vec<Element>> {
    let at = |order: u32, generator: u32, e: usize| power(root(order), generator.pow(e as u32) % order);
    let value = |z: usize, q: usize, r: usize| {
        let zeta5 = at(5, 2, 1 + 2 * (q / 10) + r / 60);
        let zeta7 = at(7, 3, 2 * z + r / 10 % 6);
        let zeta11 = at(11, 2, q % 10 + r % 10);
        times(times(zeta5, zeta7), zeta11)
    };
    (0..SLOT_ROWS).map(|row| (0..ROWS).map(|r| value(row / 20, row % 20, r)).collect()).collect()
}

/// The values of f at the slots that the map names, on one coset.
fn moved(f: &[i64], map: impl Fn(usize, usize) -> (usize, usize)) -> Vec<i64> {
    let value = |i: usize| {
        let (q, a) = map(i / ROW, i % ROW);
        f[q * ROW + a]
    };
    (0..COSET).map(value).collect()
}

/// a + k b.
fn plus(a: &[i64], k: i64, b: &[i64]) -> Vec<i64> {
    a.iter().zip(b).map(|(a, b)| a + k * b).collect()
}

/// The mixer on two wires of 5,120 values: one step over the ten shifts of the places, and nine butterflies.
fn mix_two(wires: [&[i64]; 2]) -> [Vec<i64>; 2] {
    let mut out = [vec![0; COSET], vec![0; COSET]];
    for shift in 0..10 {
        for from in 0..2 {
            let shifted = moved(wires[from], |q, a| (q / 10 * 10 + (q + shift) % 10, a));
            for to in 0..2 {
                out[to] = plus(&out[to], mixer_sign(to, from, shift), &shifted);
            }
        }
    }
    for k in 0..9 {
        let image = moved(&out[1], |q, a| match k {
            0..7 => (q, on_cycle(a, 1 << k)),
            7 => (q, a ^ HALF),
            _ => ((q + 10) % 20, a),
        });
        out = [plus(&out[0], 1, &image), plus(&out[0], -1, &image)];
    }
    out
}

/// The mixer on four wires. It multiplies 20,480 values by a matrix with entries 1 and -1 and orthogonal
/// rows.
pub fn mix(wires: &[Vec<i64>; 4]) -> [Vec<i64>; 4] {
    let [a, b] = mix_two([&wires[0], &wires[1]]);
    let [c, d] = mix_two([&wires[2], &wires[3]]);
    [plus(&a, 1, &c), plus(&b, 1, &d), plus(&a, -1, &c), plus(&b, -1, &d)]
}

/// The plaintexts of one attempt.
#[derive(Clone, Debug, PartialEq)]
pub struct Clear {
    /// The integer nonce: five polynomials that mask c s1 and six that mask c s2, 2,816 values in all.
    pub x: Vec<i64>,
    /// The exponential noise plus the mask, E + r, before the public constant joins them.
    pub masked_exponential: i64,
    /// The cell of the mask, which is its top five bits.
    pub cell: usize,
}

/// The generator in the clear, on one seed.
pub struct Model {
    points: Points,
    /// The rows of slots of seed row 0, then those of seed row 1, and so on.
    seed: Vec<SlotRow>,
}

impl Model {
    /// Takes the short value of each of the three seed rows, by coefficient. The seed is that value modulo
    /// the prime pi. It panics on other lengths.
    pub fn new(seed_values: &[Vec<i64>]) -> Self {
        assert!(seed_values.len() == SEED_ROWS && seed_values.iter().all(|w| w.len() == DEGREE));
        let (points, basis) = (Points::new(), basis());
        let seed = seed_values.par_iter().flat_map_iter(|w| points.slots(&basis, w)).collect();
        Self { points, seed }
    }

    /// The eight residues at each slot. Each is the trace 2 r0 of an inner product r0 + r1 theta of 384
    /// public values with the seed's values on the slot's cycle. At the index a, step g and the rotation d
    /// read the public value at a + 16 g and the seed at a + 16 g + d. It panics unless the vectors are as
    /// [crate::Evaluator::evaluate] takes them.
    pub fn residues(&self, vectors: &[u16]) -> Vec<Vec<u32>> {
        assert_eq!(vectors.len(), STREAMS * STREAM_LEN);
        self.outputs::<OUTPUTS>(vectors)
    }

    /// The same for the streams of N outputs.
    pub fn outputs<const N: usize>(&self, vectors: &[u16]) -> Vec<Vec<u32>> {
        assert!(vectors.iter().all(|&x| u32::from(x) < P));
        let factor = |stream: &[u16]| {
            let h: Vec<u32> = stream.iter().map(|&x| x.into()).collect();
            // The second polynomial meets the element delta, whose value at the slots is 707 theta.
            self.points.evaluate(&h[..ROW], &h[ROW..], 707)
        };
        let factors: Vec<SlotRow> = vectors.par_chunks(STREAM_LEN).map(factor).collect();
        let row = |row: usize| {
            let rotated = |r: usize| -> SlotRow {
                self.seed[r / ROTATIONS * SLOT_ROWS + row].map(|k| from_fn(|a| k[on_cycle(a, r % ROTATIONS)]))
            };
            let derived: Vec<SlotRow> = (0..DERIVED_ROWS).map(rotated).collect();
            let mut out = [[0; ROW]; N];
            for (at, factors) in factors.chunks(DERIVED_ROWS).enumerate() {
                let (output, step) = (at / STEPS, at % STEPS);
                // The first coordinate f0 k0 + 7 f1 k1 of each product, summed over the derived rows.
                let mut sum = [0u32; ROW];
                for ([f0, f1], [k0, k1]) in factors.iter().zip(&derived) {
                    for a in 0..ROW {
                        let term = f0[a].wrapping_mul(k0[a]).wrapping_add(f1[a].wrapping_mul(7 * k1[a]));
                        sum[a] = sum[a].wrapping_add(term);
                    }
                }
                for a in 0..ROW {
                    out[output][a] += 2 * (sum[on_cycle(a, 16 * step)] % P);
                }
            }
            out
        };
        let rows: Vec<[[u32; ROW]; N]> = (0..SLOT_ROWS).into_par_iter().map(row).collect();
        (0..N).map(|i| rows.iter().flat_map(|row| row[i].map(|x| x % P)).collect()).collect()
    }

    /// The seven attempts of the block with these public vectors.
    pub fn block(&self, vectors: &[u16]) -> [Clear; ATTEMPTS] {
        let residues = self.residues(vectors);
        // Six residues of a slot give three sums of one value of each step map, so a place (q, a) has nine
        // such sums.
        let mut sums = Vec::new();
        for i in 0..3 {
            let both = residues[i].iter().zip(&residues[3 + i]);
            sums.extend(both.map(|(&x, &y)| STEP_MAPS[0].value(x.into()) + STEP_MAPS[1].value(y.into())));
        }
        let sums: Vec<&[i64]> = sums.chunks(COSET).collect();
        // Eight of them add in twos to the four wires of the mixer, and the ninth serves the exponential
        // noise.
        let mixed = mix(&from_fn(|w| plus(sums[2 * w], 1, sums[2 * w + 1])));
        let units = sums[8];
        // The other two residues give four signs. The sign of a wire is a product over the three cosets.
        let sign = |w: usize, at: usize| -> i64 {
            (0..3).map(|z| signs(residues[6 + w / 2][z * COSET + at].into())[w % 2]).product()
        };
        from_fn(|k| {
            let value = |i: usize| {
                let NoncePlace { ciphertext, place, coordinate } = nonce_place(k, i / ROW);
                let (w, at) = (2 * ciphertext + coordinate, place * ROW + i % ROW);
                mixed[w][at] * sign(w, at)
            };
            let spare = |a: usize| sign(3, mask_place(k) * ROW + a);
            let bits: [i64; MASK_BITS] =
                from_fn(|i| (1 - spare(mask_bit(k, i)) * spare(on_cycle(mask_bit(k, i), 1))) / 2);
            let mask: i64 = (0..MASK_BITS).map(|i| bits[i] * bit_weight(i) as i64).sum();
            let sum = |range: Range<usize>| -> i64 {
                range.map(|i| units[(SQUARE_PLACES[k] + i / ROW * 10) * ROW + i % ROW]).sum()
            };
            let [(first, first_weight), (second, second_weight)] = SQUARES;
            let squares = first_weight as i64 * sum(second..first + second).pow(2)
                + second_weight as i64 * sum(0..second).pow(2);
            let smooth = |i: usize| {
                let (place, a) = smoothing_slot(k, i);
                smoothing_weight(i) as i64 * units[place * ROW + a]
            };
            Clear {
                x: (0..POLYS * ROW).map(value).collect(),
                masked_exponential: squares + (0..SMOOTHING_TERMS).map(smooth).sum::<i64>() + mask,
                cell: bits[..5].iter().fold(0, |cell, &bit| 2 * cell + bit as usize),
            }
        })
    }
}

#[cfg(test)]
mod tests;
