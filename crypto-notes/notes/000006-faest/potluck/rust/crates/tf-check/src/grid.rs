//! The weighted sum of all relations, as a polynomial in two variables.
//!
//! The 64 values of an operand in one lane sit at the points `(0..8, 0..8)` of GF(16)^2, and define
//! a polynomial of degree 7 in each variable. Products of two are determined on `(0..15, 0..15)`.

use crate::tower::{G, Sliced, W, add, embed, mul, part, product, times};
use crate::vector::{Prefetcher, Vector};
use crate::weights::{RUNS, Weights, outer_product};
use crate::{Gate, Relation, Transcript, Wire};
use std::arch::x86_64::_mm_clmulepi64_si128;
use std::hint::black_box;
use tf_core::{BitMatrix, Gf128};

/// The number of values that determine a factor, in one variable.
pub const INSIDE: usize = 8;
/// The number of further values that determine a product.
const OUTSIDE: usize = 7;
pub const POINTS: usize = INSIDE + OUTSIDE;

/// A weighted sum of elements of GF(16). For each coordinate it has the three parts of a Karatsuba
/// product of polynomials in θ: of the low halves, the high halves, and the sums of both.
type Sum = [[Gf128; 3]; 4];

/// This party's shares of the polynomial's values, row by row: Shamir shares at the gates and
/// additive shares elsewhere.
pub fn evaluate(transcript: &Transcript, weights: &Weights) -> Vec<Gf128> {
    let mut sums = vec![[Sum::default(); POINTS]; POINTS];
    for (kind, kind_weights) in transcript.kinds.iter().zip(&weights.kinds) {
        let keys: Vec<_> = weights.keys(kind_weights).as_chunks().0.iter().map(Key::new).collect();
        let mut scratch = Vector::zeros(4 * kind.gate.operands.len() * OUTSIDE * (INSIDE + 1));
        for (index, keys) in keys.chunks(kind.gate.relations.len()).enumerate() {
            let tile = &kind.tiles[index];
            let upcoming = Prefetcher::new(kind.tiles.get(index + 1).unwrap_or(tile));
            add_tile(&mut sums, kind.gate, tile, keys, scratch.as_chunks_mut().0, upcoming);
        }
    }

    let (half, whole) = (weights.powers[64], weights.powers[128]);
    let parts = outer_product(&[1, 2, 4, 8].map(embed), &[Gf128::ONE ^ half, half ^ whole, half]);
    let bit_weights = outer_product(&parts, &weights.powers[..128]);
    let sums = BitMatrix::from_elements(sums.as_flattened().as_flattened().as_flattened())
        .reshape(POINTS * POINTS, bit_weights.len());
    sums.mix_lanes(&BitMatrix::from_elements(&bit_weights).transpose()).to_elements()
}

fn add_tile(
    sums: &mut [[Sum; POINTS]],
    gate: &Gate,
    tile: &[Vector],
    keys: &[Key],
    scratch: &mut [Sliced],
    mut upcoming: Prefetcher,
) {
    // Both parts hold the operands of one point side by side. `right` is the end of the current
    // row, and `below` is the start of every row without gates.
    let count = gate.operands.len();
    let (right, below) = scratch.split_at_mut(OUTSIDE * count);
    let extend_wire = |wire: &Wire, first: usize, step, output: &mut [Sliced], output_step| {
        let (input, output) = (&wire.of(tile)[first * wire.width..], &mut output[wire.index..]);
        match wire.width {
            2 => extend::<2>(input.as_chunks().0, step, output, output_step),
            _ => extend::<4>(input.as_chunks().0, step, output, output_step),
        }
    };
    for (row, sums) in sums[..INSIDE].iter_mut().enumerate() {
        gate.operands.iter().for_each(|wire| extend_wire(wire, INSIDE * row, 1, right, count));
        for (relation, key) in gate.relations.iter().zip(keys) {
            let results = &relation.result.of(tile)[INSIDE * row * relation.result.width..];
            match relation.result.width {
                2 => add_results::<2>(&mut sums[..INSIDE], results, key, &mut upcoming),
                _ => add_results::<4>(&mut sums[..INSIDE], results, key, &mut upcoming),
            }
            add_products(&mut sums[INSIDE..], right, count, relation, key, &mut upcoming);
        }
    }
    for wire in gate.operands {
        (0..INSIDE).for_each(|column| {
            extend_wire(wire, column, INSIDE, &mut below[column * count..], INSIDE * count)
        });
    }
    for (left, sums) in below.chunks(INSIDE * count).zip(&mut sums[INSIDE..]) {
        (0..count).for_each(|operand| extend(&left[operand..], count, &mut right[operand..], count));
        for (relation, key) in gate.relations.iter().zip(keys) {
            add_products(&mut sums[..INSIDE], left, count, relation, key, &mut upcoming);
            add_products(&mut sums[INSIDE..], right, count, relation, key, &mut upcoming);
        }
    }
}

#[inline(never)]
fn add_results<const N: usize>(sums: &mut [Sum], results: &[Vector], key: &Key, upcoming: &mut Prefetcher) {
    let key = *key;
    for (sum, &result) in sums.iter_mut().zip(results.as_chunks::<N>().0) {
        upcoming.fetch(2);
        key.add(sum, result);
    }
}

#[inline(never)]
fn add_products(
    sums: &mut [Sum],
    points: &[Sliced],
    count: usize,
    relation: &Relation,
    key: &Key,
    upcoming: &mut Prefetcher,
) {
    const GW: usize = product(G, W);
    let key = *key;
    for (sum, operands) in sums.iter_mut().zip(points.chunks(count)) {
        upcoming.fetch(2);
        let mut value = [Vector::ZERO; 4];
        for &(coefficient, x, y) in relation.products {
            let x = match (coefficient, operands[x.index]) {
                (1, x) => x,
                (G, x) => times::<G>(x),
                (W, x) => times::<W>(x),
                (GW, x) => times::<GW>(x),
                _ => unreachable!("coefficients are basis elements"),
            };
            value = add(value, mul(x, operands[y.index]));
        }
        key.add(sum, value);
    }
}

/// The key of each run, and the sum of its two halves.
#[derive(Clone, Copy)]
struct Key([[Gf128; 2]; RUNS]);

impl Key {
    fn new(keys: &[Gf128; RUNS]) -> Self {
        Self(keys.map(|key| [key, key ^ Gf128::new(key.to_u128() >> 64)]))
    }

    /// Adds the weighted lanes of `value` to `sum`.
    #[inline(always)]
    fn add<const N: usize>(&self, sum: &mut Sum, value: [Vector; N]) {
        let mut staged = [[Vector::ZERO; 2]; N];
        for bit in 0..N {
            staged[bit] = [value[bit], value[bit] ^ value[bit].high_halves()];
        }
        // Reloading each run from memory is cheaper than extracting it from a register.
        black_box(&mut staged);
        for bit in 0..N {
            let (runs, half_sums) = Vector::elements(&staged[bit]).split_at(RUNS);
            let [mut low, mut high, mut both] = sum[bit];
            for run in 0..RUNS {
                let [key, half_sum] = self.0[run];
                // SAFETY: `tf_core` only compiles with PCLMULQDQ enabled.
                unsafe {
                    low ^= Gf128(_mm_clmulepi64_si128::<0x00>(key.0, runs[run].0));
                    high ^= Gf128(_mm_clmulepi64_si128::<0x11>(key.0, runs[run].0));
                    both ^= Gf128(_mm_clmulepi64_si128::<0x00>(half_sum.0, half_sums[run].0));
                }
            }
            sum[bit] = [low, high, both];
        }
    }
}

/// The polynomial that vanishes on the first `span` elements, at `point`.
const fn vanishing(span: usize, point: usize) -> usize {
    if span == 1 { point } else { vanishing(span / 2, product(point, point) ^ point) }
}

/// From a polynomial's values at 0 to 7, `step` apart, to those at 8 to 14: an inverse and a forward
/// additive FFT (Lin, Chung and Han, FOCS 2014).
#[inline(never)]
fn extend<const N: usize>(input: &[[Vector; N]], step: usize, output: &mut [Sliced], output_step: usize) {
    let mut values = [[Vector::ZERO; 4]; INSIDE];
    for point in 0..INSIDE {
        values[point] = part(input[point * step], 0);
    }
    macro_rules! interpolate {
        ($span:literal: $($low:literal)*) => {$(
            values[$low + $span] = add(values[$low + $span], values[$low]);
            values[$low] = add(values[$low], times::<{ vanishing($span, $low) }>(values[$low + $span]));
        )*};
    }
    macro_rules! evaluate {
        ($span:literal: $($low:literal)*) => {$(
            values[$low] = add(values[$low], times::<{ vanishing($span, 8 + $low) }>(values[$low + $span]));
            values[$low + $span] = add(values[$low + $span], values[$low]);
        )*};
    }
    interpolate!(1: 0 2 4 6);
    interpolate!(2: 0 1 4 5);
    interpolate!(4: 0 1 2 3);
    evaluate!(4: 0 1 2 3);
    evaluate!(2: 0 1 4 5);
    evaluate!(1: 0 2 4 6);
    for point in 0..OUTSIDE {
        output[point * output_step] = values[point];
    }
}

/// The weights that turn a polynomial's values on `(0..side, 0..side)` into its value at `point`.
pub fn interpolation_weights(side: usize, point: &[Gf128]) -> Vec<Gf128> {
    let embedded: [Gf128; 16] = std::array::from_fn(embed);
    let weight = |node: usize, at: Gf128| {
        let others = (0..side).filter(|&other| other != node);
        let denominator = others.clone().fold(1, |all, other| product(all, node ^ other));
        let inverse = (0..14).fold(1, |power, _| product(power, denominator));
        others.fold(embedded[inverse], |all, other| all * (at ^ embedded[other]))
    };
    let weights = |at| (0..side).map(|node| weight(node, at)).collect::<Vec<_>>();
    outer_product(&weights(point[0]), &weights(point[1]))
}
