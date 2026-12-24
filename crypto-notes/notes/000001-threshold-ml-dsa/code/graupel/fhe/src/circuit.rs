//! The circuit that expands the encrypted seed into one block of seven attempts.
//!
//! The plaintext space has 15,360 slots (z, q, a), in three cosets z of 20 places q with 256 indices a. The
//! function [Circuit::evaluate] walks through the steps, and each submodule holds one stage. The levels count
//! the chain primes that a ciphertext has left: 29 at the start, 18 after the polynomials modulo p, 9 after
//! the lift of values to p^4 (10 after the lift of signs), and 6 at the outputs.
//!
//! Modulus switching divides a BGV plaintext by the primes that it drops. Each ciphertext records the factor
//! that it has gathered in this way, and public scalars are chosen so that the factors of terms in a sum
//! agree.
use crate::bgv::{Ciphertext, Context, Halves, LEVELS, PRIMES, Plaintext, SwitchingKey, dropped};
use crate::cache::Cache;
use crate::generator::*;
use crate::kernel::{ROW, mulm, powm, product};
use crate::keys::*;
use crate::memory::Limbs;
use crate::noise::{self, KEY_BOUNDS, NoiseBound};
use crate::parallel::*;
use crate::plaintext::{DEGREE, FULL, P, P4, Slot, Slots, inverse_p4, mul_p4, slot_row};
use crate::table::{Row, place};
use std::ops::Range;
use std::sync::Arc;

mod coefficients;
mod gate;
mod lift;
mod mixer;
mod polynomial;
mod residues;

pub use gate::{ONE_HOT_FACTOR, one_hot_row};
use polynomial::{ALL_384, ODD_767};
use residues::Seed;
pub use residues::{DERIVED_ROWS, OUTPUTS, ROTATIONS, RowKernel, SEED_ROWS, STEPS, STREAM_LEN, STREAMS};

/// The level of the outputs. The product of the six primes that remain is Q.
pub const BOTTOM: usize = 6;
/// The level of the map from slots to coefficients.
const TO_COEFFICIENTS: usize = 7;
/// The level of the values of the polynomials modulo p.
const EVALUATED: usize = 18;
/// The rows that hold the conjugate key, and the level at which a table holds them.
pub const CONJUGATE_ROWS: usize = 5;
pub const CONJUGATE_LEVEL: usize = 8;

/// The factor that the circuit leaves on the nonce before its last modulus switch. The lift of a sign gives
/// 16 times the sign. It starts at level 14, where two factors of its last product drop two primes each. That
/// product drops two more at level 12, and the product with the mixer's output drops two at level 9.
pub fn nonce_factor() -> u64 {
    let in_lift = product([dropped(14, 2), dropped(14, 2), dropped(12, 2)], P4);
    mul_p4(16, inverse_p4(mul_p4(in_lift, dropped(9, 2))))
}

/// a / b modulo p^4.
fn over(a: u64, b: u64) -> u64 {
    mul_p4(a, inverse_p4(b))
}

/// The same ciphertext, read with another factor on its plaintext.
fn with_factor(mut a: Ciphertext, factor: u64) -> Ciphertext {
    a.factor = factor;
    a
}

/// Runs an even count of like tasks two at a time, which keeps the threads busy and bounds the memory.
fn side_by_side(count: usize, task: impl Fn(usize) -> Ciphertext + Sync) -> Vec<Ciphertext> {
    let half = |first: usize| Vec::from_iter((first..first + count / 2).map(&task));
    let (low, high) = join(|| half(0), || half(count / 2));
    low.into_iter().chain(high).collect()
}

/// An element of Z[X, eta, delta] has one row of values for each of four classes of rows. Here eta is the sum
/// of zeta_5 and its inverse, and delta is the square root of -7 in Z[zeta_7].
fn class_of(row: usize) -> usize {
    row / 60 % 2 * 2 + row / 10 % 2
}

/// The place of slot j of the main ring in such a short list of values.
fn class_index(j: usize) -> usize {
    class_of(j / ROW) * ROW + j % ROW
}

/// What the circuit gives, all at the bottom level.
pub struct Outputs {
    /// For each attempt, 40 u under the main key.
    pub products: Vec<Ciphertext>,
    /// For each attempt, E + r less the constant part of the mask, under the main key.
    pub exponentials: Vec<Ciphertext>,
    /// The second nonce ciphertext under the main key. Its free rows carry the one-hot form of each mask's
    /// cell.
    pub one_hot: Ciphertext,
    /// The two ciphertexts that hold all nonces, under the opening key.
    pub nonces: [Ciphertext; 2],
}

/// The public plaintexts that are formed at their first use.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Constant {
    /// Picks the top five mask bits of three attempts.
    TopBits(usize),
    /// One half, at the slots of the one-hot vectors.
    Half,
    /// One half or minus one half there, by one bit of the slot's index.
    SignedHalf(usize),
    /// Clears the rows that a wire leaves free.
    UsedRows(bool),
    /// Picks and weighs one kind of term of E + r for one attempt.
    Weights(usize, usize),
}

pub struct Circuit {
    pub cx: Context,
    pub slots: Slots,
    pub keys: Vec<SwitchingKey>,
    seed: Seed,
    pub conjugate_key: Vec<Ciphertext>,
    /// The transform of one row of 256 values, for each prime of the chain.
    pub rows: Vec<RowKernel>,
    /// For each residue modulo p, the coordinates on zeta_5 + zeta_5^4 and zeta_5^2 + zeta_5^3 of a short
    /// element that equals it modulo pi.
    short: Vec<[i32; 2]>,
    cell_polynomials: [Vec<u64>; 2],
    lift_polynomials: [[Vec<u64>; 4]; 2],
    quarter_polynomial: Vec<u64>,
    /// The element delta.
    delta: Plaintext,
    /// The diagonals of the map from slots to coefficients, on the four classes of rows alone.
    diagonals: Vec<Plaintext<Vec<u32>>>,
    constants: Cache<(Constant, usize, u64), Plaintext>,
}

impl Circuit {
    /// All that needs no row of a table.
    pub fn new() -> Self {
        let (cx, slots) = (Context::new(), Slots::new());
        // The sum of (-1)^k zeta_7^(3^k). The bases of Z[zeta_5] and Z[zeta_11] each sum to -1.
        let delta = |j: usize| if j.is_multiple_of(ROW) { 1 - 2 * (j / ROW / 10 % 2) as i64 } else { 0 };
        let short = |k: u64| {
            let x = cx.power(1).flatten([-(k as i64); 4]);
            [x[0] as i32, x[1] as i32]
        };
        Self {
            keys: empty_keys(),
            seed: Seed::default(),
            conjugate_key: vec![],
            rows: PRIMES[..LEVELS].iter().map(|&p| RowKernel::new(p)).collect(),
            short: (0..P).map(short).collect(),
            cell_polynomials: STEP_MAPS.each_ref().map(StepMap::cell_polynomial),
            lift_polynomials: STEP_MAPS.each_ref().map(StepMap::lift_polynomials),
            quarter_polynomial: quarter_polynomial(),
            delta: cx.plain(&Vec::from_iter((0..DEGREE).map(delta)), TO_COEFFICIENTS),
            diagonals: coefficients::diagonals(&cx, &slots),
            constants: Cache::default(),
            cx,
            slots,
        }
    }

    /// The halves of a row of the table, with the kernels' Montgomery factor.
    pub fn in_slots(&self, row: &Row, mut halves: [Vec<u32>; 2]) -> Halves {
        for (limb, &p) in halves.iter_mut().flat_map(|half| half.chunks_mut(DEGREE).zip(&row.primes)) {
            let kernel = &self.cx.kernels[place(p)];
            kernel.smul(limb, kernel.r());
        }
        halves.map(|half| Limbs::from_words(&half))
    }

    /// A row of the conjugate key, from the table's form one level up. The modulus switch divides the row's
    /// error away, so that only public rounding remains.
    ///
    /// The bound before the switch covers the plaintext and the error. The plaintext sums eleven products of
    /// a column with 240 entries of size at most f/2 and a polynomial with 256 coefficients of size at most
    /// 32, where f is the largest l1 norm of a row of the matrix of pi^4. The bound keeps a spare factor of
    /// 2, and adds pi^4 times the error. The table's row carries the prime that the switch drops, so the
    /// factor is 1 afterwards.
    pub fn lower_conjugate(&self, c: Halves) -> Ciphertext {
        let l1 = |row: &[i64; 4]| row.iter().map(|x| x.abs() as f64).sum::<f64>();
        let f = self.cx.power(FULL).matrix.iter().map(l1).fold(0.0, f64::max);
        let [t0, t1] = noise::pi_power(FULL);
        let e = 11.0 * DEGREE as f64 * f * 32.0
            + KEY_BOUNDS.one * KEY_BOUNDS.row * t0.abs().max(t1.abs()) * 1.001;
        let bound = Some(Arc::new(NoiseBound::opaque(e)));
        let stored = Ciphertext { c, level: CONJUGATE_LEVEL, factor: 1, e: FULL, bound };
        with_factor(self.cx.rescale(stored, 1), 1)
    }

    /// A row of the conjugate key as the table stores it, before the rescale of lower_conjugate.
    #[cfg(test)]
    pub(crate) fn stored_conjugate(&self, row: &Row, halves: [Vec<u32>; 2]) -> Ciphertext {
        let c = self.in_slots(row, halves);
        let l1 = |row: &[i64; 4]| row.iter().map(|x| x.abs() as f64).sum::<f64>();
        let f = self.cx.power(FULL).matrix.iter().map(l1).fold(0.0, f64::max);
        let [t0, t1] = noise::pi_power(FULL);
        let e = 11.0 * DEGREE as f64 * f * 32.0
            + KEY_BOUNDS.one * KEY_BOUNDS.row * t0.abs().max(t1.abs()) * 1.001;
        Ciphertext {
            c,
            level: CONJUGATE_LEVEL,
            factor: 1,
            e: FULL,
            bound: Some(Arc::new(NoiseBound::opaque(e))),
        }
    }

    /// The image of a under the map of a key.
    pub fn apply(&self, a: &Ciphertext, key: usize) -> Ciphertext {
        self.cx.apply(a, &self.keys[key])
    }

    /// The images under several maps, which share one decomposition.
    pub fn apply_all(&self, a: &Ciphertext, keys: Range<usize>) -> Vec<Ciphertext> {
        self.cx.apply_all(a, &Vec::from_iter(&self.keys[keys]))
    }

    fn add(&self, a: &Ciphertext, b: &Ciphertext) -> Ciphertext {
        self.cx.add(a, b, false)
    }

    /// b plus the image of a.
    pub fn add_image(&self, b: &Ciphertext, a: &Ciphertext, key: usize) -> Ciphertext {
        self.add(b, &self.apply(a, key))
    }

    /// A product at level 18 or below, which then drops this many primes.
    fn mul(&self, a: &Ciphertext, b: &Ciphertext, drop: usize) -> Ciphertext {
        self.cx.mul(a, b, &self.keys[RELINEARIZE_LOW], drop)
    }

    /// The plaintext modulo pi^e with scale times value(row, a) at the slot with index a of each slot row.
    /// The name fixes e and the values.
    fn constant(
        &self,
        name: Constant,
        (level, e): (usize, u32),
        scale: u64,
        value: impl Fn(usize, usize) -> u64,
    ) -> Arc<Plaintext> {
        self.constants.get((name, level, scale), || {
            let (m, mut v) = (P.pow(e), vec![Slot(0, 0); DEGREE]);
            for row in (0..60).map(|k| slot_row(k / 20, k % 20)) {
                for a in 0..ROW {
                    v[row * ROW + slot_of(a)] = Slot(mulm(value(row, a) % m, scale % m, m), 0);
                }
            }
            self.cx.plain(&self.slots.encode(&v, self.cx.power(e)), level)
        })
    }

    /// The four wires of the nonce: the mixer's outputs times their signs, at level 7.
    fn signed_wires(&self, wires: &[Ciphertext; 4], signs: &[Ciphertext]) -> Vec<Ciphertext> {
        let cx = &self.cx;
        let mixed: Vec<Ciphertext> = wires.par_chunks(2).flat_map(|pair| self.mix(pair)).collect();
        let signed = |w: usize| {
            // The last wire leaves the rows of mask bits and of one-hot vectors empty.
            let free =
                |row| (0..ATTEMPTS).any(|k| row == one_hot_row(k) || row == slot_row(0, mask_place(k)));
            let (sign, last) = (&signs[w], w == 3);
            let used = |row, _| !(last && free(row)) as u64;
            // The mask carries the prime that the next switch drops, so the sign keeps its factor.
            let mask =
                self.constant(Constant::UsedRows(last), (sign.level, FULL), dropped(sign.level, 1), used);
            let sign = with_factor(cx.rescale(cx.ptmul(sign, &mask), 1), sign.factor);
            // The last butterfly of the mixer joins its two halves.
            self.mul(&cx.add(&mixed[w % 2], &mixed[2 + w % 2], w >= 2), &sign, 2)
        };
        (0..4).into_par_iter().map(signed).collect()
    }

    /// One block, from its public vectors.
    pub fn evaluate(&self, vectors: &[u16]) -> Outputs {
        self.evaluate_with_units(vectors).0
    }

    /// The same, and the ciphertext whose coset 0 holds the ninth unit of each place, at level 9.
    pub fn evaluate_with_units(&self, vectors: &[u16]) -> (Outputs, Ciphertext) {
        let cx = &self.cx;

        // Each slot takes eight pseudorandom residues modulo p. Six go to the numbers of their cells, three
        // in each step map, and two to iota^quarter.
        let evaluate = |i: usize, x: Ciphertext| match i {
            0..6 => self.polynomial(x, &self.cell_polynomials[i / 3], &ODD_767),
            _ => self.polynomial(
                cx.mul(&x, &x, &self.keys[RELINEARIZE], 1),
                &self.quarter_polynomial,
                &ALL_384,
            ),
        };
        let mut cells = side_by_side(OUTPUTS, |i| evaluate(i, self.residue(vectors, i)));
        let quarters = cells.split_off(6);

        // The values of the step maps and four signs, modulo p^4. The one-hot vectors stay modulo p.
        let values = side_by_side(6, |i| self.lift_value(cells[i].clone(), &self.lift_polynomials[i / 3]));
        let signs: Vec<Ciphertext> = quarters.par_iter().flat_map(|u| self.signs(u)).collect();
        let (mut one_hot, signs): (_, Vec<Ciphertext>) = join(
            || self.one_hot(signs[3].clone()),
            || signs.par_iter().map(|s| self.lift_sign(s.clone())).collect(),
        );

        // A unit is one value of each map. Three ciphertexts on three cosets give nine units at each (q, a)
        // of coset 0. Eight add in twos to the wires of the mixer, and the ninth serves the exponential
        // noise.
        let units: Vec<Ciphertext> = (0..3).map(|i| self.add(&values[i], &values[3 + i])).collect();
        let mut moved: Vec<_> =
            units.par_iter().map(|u| self.apply_all(u, NEXT_COSET..NEXT_COSET + 2)).collect();
        let wires = [
            self.add(&units[0], &moved[0][0]),
            self.add(&moved[0][1], &units[1]),
            self.add(&moved[1][0], &moved[1][1]),
            self.add(&units[2], &moved[2][0]),
        ];
        let ninth = &moved[2][1];
        let (mut x, (squares, bits)) = join(
            || self.signed_wires(&wires, &signs),
            || join(|| self.squares(ninth), || self.sign_products(&signs[3])),
        );
        let ninth = cx.rescale(ninth.clone(), 2);

        // The one-hot vectors ride in the free rows of the last wire, read at the scale of p^4.
        let cofactor = self.slots.value(cx.power(1).cofactor) % P;
        assert_eq!(one_hot.factor % P, product([ONE_HOT_FACTOR, powm(cofactor, 3, P), x[3].factor], P));
        cx.raise(&mut one_hot);
        one_hot.factor = x[3].factor;
        cx.add_assign(&mut x[3], &one_hot, false);

        // Two wires become the two coordinates of one ciphertext, whose slots then go to coefficients of X.
        // There a product with a row of the conjugate key is a product of polynomials.
        let half = |x: &[Ciphertext]| {
            let wide = self.to_coefficients(self.add(&x[0], &cx.ptmul(&x[1], &self.delta)));
            assert_eq!(wide.factor, nonce_factor());
            let under_main = cx.rescale(wide.clone(), 1);
            let (products, under_opening): (Vec<_>, _) = join(
                || self.conjugate_key[..3].par_iter().map(|s| self.mul(&wide, s, 1)).collect(),
                || self.apply(&under_main, TO_OPENING),
            );
            (products, under_main, under_opening, wide)
        };
        let terms = [&bits, &ninth, &squares[0], &squares[1]];
        let (exponentials, (first, second)) = join(
            || (0..ATTEMPTS).into_par_iter().map(|k| self.masked_exponential(k, terms)).collect(),
            || join(|| half(&x[..2]), || half(&x[2..])),
        );
        // The last attempt lies in both ciphertexts.
        let terms = [(&first.3, &self.conjugate_key[3]), (&second.3, &self.conjugate_key[4])];
        let last = cx.mul_sum(&terms, None, TO_COEFFICIENTS, first.3.factor, &self.keys[RELINEARIZE_LOW], 1);
        let products = first.0.into_iter().chain(second.0).chain([last]).collect();
        let out = Outputs { products, exponentials, one_hot: second.1, nonces: [first.2, second.2] };
        (out, moved[2].swap_remove(1))
    }
}

#[cfg(test)]
mod listed;
#[cfg(test)]
mod tests;
