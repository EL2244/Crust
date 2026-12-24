//! The plaintext side: the prime pi of norm p = 769 in the real subring of Z[zeta_5], and the slots.
//!
//! Modulo pi^4, the main ring splits into 15,360 copies of the ring of pairs a + b theta modulo p^4, with
//! theta^2 = 7. They lie on 60 of the 240 rows of embeddings, the *slot rows*, and on their conjugates under
//! the Frobenius map.
use crate::kernel::{ROW, entry, exponent, power_of_generator, powm};
use crate::parallel::*;
use std::array::from_fn;

/// The norm p of pi.
pub const P: u64 = 769;
/// The largest power of pi in use.
pub const FULL: u32 = 4;
/// p^4.
pub const P4: u64 = P * P * P * P;
/// The rows of the main ring.
pub const ROWS: usize = 240;
/// The degree of the main ring.
pub const DEGREE: usize = ROWS * ROW;
/// The length of one of its four parts over the small ring.
pub const PART: usize = DEGREE / 4;
/// The odd primes of the main ring, each with the rows between two entries of its axis.
pub const ODD: [(usize, usize); 3] = [(5, 60), (7, 10), (11, 1)];

/// An element of Z[zeta_5] in the basis zeta_5^(2^i).
pub type Cyclotomic5 = [i64; 4];
const PI: Cyclotomic5 = [-9, 16, -9, 16];
/// 769 / pi.
const COFACTOR: Cyclotomic5 = [-16, 9, -16, 9];

fn times(x: Cyclotomic5, y: Cyclotomic5) -> Cyclotomic5 {
    let mut powers = [0; 5];
    for (i, j) in (0..16).map(|k| (k / 4, k % 4)) {
        powers[((1 << i) + (1 << j)) % 5] += x[i] * y[j];
    }
    from_fn(|i| powers[(1 << i) % 5] - powers[0])
}

/// pi^e, with the matrices of the products by pi^e and by 769^e / pi^e.
pub struct PiPower {
    pub value: Cyclotomic5,
    pub cofactor: Cyclotomic5,
    pub matrix: [Cyclotomic5; 4],
    inverse: [Cyclotomic5; 4],
    norm: i128,
}

impl PiPower {
    pub fn new(e: u32) -> Self {
        let power = |x: Cyclotomic5| (0..e).fold([-1; 4], |a, _| times(a, x));
        let matrix = |x: Cyclotomic5| from_fn(|i| from_fn(|j| times(x, from_fn(|k| (k == j) as i64))[i]));
        let (value, cofactor) = (power(PI), power(COFACTOR));
        Self { value, cofactor, matrix: matrix(value), inverse: matrix(cofactor), norm: P.pow(e) as i128 }
    }

    /// round(x / pi^e).
    pub fn quotient(&self, x: Cyclotomic5) -> Cyclotomic5 {
        let at = |i: usize, j: usize| self.inverse[i][j] as i128;
        from_fn(|i| {
            (2 * (0..4).map(|j| at(i, j) * x[j] as i128).sum::<i128>() + self.norm).div_euclid(2 * self.norm)
                as i64
        })
    }

    /// x - pi^e round(x / pi^e), which is short.
    pub fn flatten(&self, x: Cyclotomic5) -> Cyclotomic5 {
        let at = |i: usize, j: usize| self.matrix[i][j];
        let quotient = self.quotient(x);
        from_fn(|i| x[i] - (0..4).map(|j| at(i, j) * quotient[j]).sum::<i64>())
    }

    /// Flattens each group of four values that lie a quarter of the length apart.
    pub fn flatten_all(&self, x: &mut [i64]) {
        let part = x.len() / 4;
        for i in 0..part {
            let flat = self.flatten(from_fn(|a| x[a * part + i]));
            (0..4).for_each(|a| x[a * part + i] = flat[a]);
        }
    }

    /// A short element for the scalar k. Small scalars stay as they are.
    pub fn scalar(&self, k: u64) -> Cyclotomic5 {
        let k = centred(k % self.norm as u64, self.norm as u64);
        if k.abs() > 64 { self.flatten([-k; 4]) } else { [-k; 4] }
    }
}

pub fn centred(x: u64, m: u64) -> i64 {
    if x > m / 2 { x as i64 - m as i64 } else { x as i64 }
}

/// x modulo p^4, for x below 2^78, by Barrett's rule.
#[inline]
fn reduced(x: u128) -> u64 {
    const RECIPROCAL: u128 = (1 << 80) / P4 as u128;
    let rest = (x as u64).wrapping_sub(((((x >> 38) * RECIPROCAL) >> 42) as u64).wrapping_mul(P4));
    let rest = rest.min(rest.wrapping_sub(2 * P4));
    rest.min(rest.wrapping_sub(P4))
}

pub fn mul_p4(a: u64, b: u64) -> u64 {
    reduced(a as u128 * b as u128)
}

/// The inverse modulo p^4.
pub fn inverse_p4(a: u64) -> u64 {
    powm(a, P4 / P * (P - 1) - 1, P4)
}

/// The names under which the modules bgv and noise take this arithmetic, which serve another largest power too.
pub type Factor = u64;
pub use {inverse_p4 as inverse_full, mul_p4 as mul_full};

/// p^e.
pub fn power_of_p(e: u32) -> Factor {
    P.pow(e)
}

/// The power of the unit zeta_5 + zeta_5^4 in the generator of the ideal pi^e. Here the generator is pi^e itself.
pub fn twist(_e: u32) -> u32 {
    0
}

/// a + b theta modulo p^4, with theta^2 = 7.
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Slot(pub u64, pub u64);

impl Slot {
    pub fn int(x: i64) -> Self {
        Self(x.rem_euclid(P4 as i64) as u64, 0)
    }

    #[inline]
    pub fn mul(self, o: Self) -> Self {
        let (a, b, c, d) = (self.0 as u128, self.1 as u128, o.0 as u128, o.1 as u128);
        Self(reduced(a * c + 7 * reduced(b * d) as u128), reduced(a * d + b * c))
    }

    #[inline]
    pub fn add(self, o: Self) -> Self {
        let sum = |x: u64| x.min(x.wrapping_sub(P4));
        Self(sum(self.0 + o.0), sum(self.1 + o.1))
    }

    #[inline]
    pub fn sub(self, o: Self) -> Self {
        self.add(Self(P4 - o.0, P4 - o.1))
    }

    pub fn conj(self) -> Self {
        Self(self.0, (P4 - self.1) % P4)
    }

    pub fn pow(self, e: u128) -> Self {
        let step = |a: Self, i: u32| if e >> i & 1 == 1 { a.mul(a).mul(self) } else { a.mul(a) };
        (0..128 - e.leading_zeros()).rev().fold(Self(1, 0), step)
    }
}

/// The row with these indices on the three odd axes.
pub fn row(j5: usize, j7: usize, j11: usize) -> usize {
    j5 % 4 * 60 + j7 % 6 * 10 + j11 % 10
}

/// The row of place q < 20 in coset z < 3. pi vanishes at these 60 rows and at their conjugates.
pub fn slot_row(z: usize, q: usize) -> usize {
    row(1 + 2 * (q / 10), 2 * z, q % 10)
}

/// The transform of the main ring over the pairs.
pub struct Slots {
    /// The powers of the 512-th root psi, and of the root of each odd prime.
    pub psi: Vec<Slot>,
    omega: [Vec<Slot>; 3],
    /// delta = delta_theta theta is the value at the slot rows of the element that swaps sign under the
    /// Frobenius map.
    pub delta_theta: u64,
    /// The coefficients at X^0 of the element with 1 at the slot rows and 0 at all other rows.
    on_slot_rows: Vec<Slot>,
}

impl Slots {
    pub fn new() -> Self {
        let (root, m) = (Slot(7, 1).pow(3 * (P as u128).pow(6)), 512 * 385);
        let powers = |order: usize| {
            let w = root.pow((m / order) as u128);
            (0..order).map(|e| w.pow(e as u128)).collect::<Vec<_>>()
        };
        let omega = ODD.map(|(r, _)| powers(r));
        let term = |k: usize| omega[1][power_of_generator(7, k)];
        let delta = (0..6).fold(Slot(0, 0), |a, k| if k % 2 == 0 { a.add(term(k)) } else { a.sub(term(k)) });
        let this = Self { psi: powers(512), delta_theta: delta.1, omega, on_slot_rows: vec![] };
        let mut column = vec![Slot(0, 0); ROWS];
        (0..60).for_each(|k| column[slot_row(k / 20, k % 20)] = Slot(1, 0));
        this.odd_part(&mut column, true);
        Self { on_slot_rows: column, ..this }
    }

    /// The value of an element of the real subring of Z[zeta_5] at the slot rows. Any theta part is dropped.
    pub fn value(&self, x: Cyclotomic5) -> u64 {
        let term = |k: usize| Slot::int(x[k]).mul(self.omega[0][power_of_generator(5, k + 1)]);
        (0..4).fold(Slot(0, 0), |a, k| a.add(term(k))).0
    }

    fn odd_part(&self, a: &mut [Slot], back: bool) {
        let width = a.len() / ROWS;
        for (omega, (r, stride)) in self.omega.iter().zip(ODD) {
            let scale = Slot(inverse_p4(r as u64), 0);
            let entry = |e: usize| if back { omega[r - e].sub(Slot(1, 0)).mul(scale) } else { omega[e] };
            let (source, matrix): (_, Vec<Slot>) =
                (a.to_vec(), (0..2 * r).map(|k| entry(power_of_generator(r, k))).collect());
            a.par_chunks_mut(width).enumerate().for_each(|(at, out)| {
                let j = at / stride % (r - 1);
                for (i, out) in out.iter_mut().enumerate() {
                    let term =
                        |k: usize| source[(at - j * stride + k * stride) * width + i].mul(matrix[j + k]);
                    *out = (0..r - 1).fold(Slot(0, 0), |sum, k| sum.add(term(k)));
                }
            });
        }
    }

    /// Coefficients of X to slots, on one row.
    #[cfg(test)]
    pub fn forward_row(&self, row: &mut [Slot]) {
        for stage in 0..8 {
            for (i, block) in row.chunks_mut(ROW >> stage).enumerate() {
                let (w, (low, high)) =
                    (self.psi[exponent((1 << stage) + i) / 2], block.split_at_mut(ROW >> (stage + 1)));
                low.iter_mut().zip(high).for_each(|(u, v)| (*u, *v) = (u.add(v.mul(w)), u.sub(v.mul(w))));
            }
        }
    }

    #[cfg(test)]
    pub fn forward(&self, a: &mut [Slot]) {
        a.par_chunks_mut(ROW).for_each(|row| self.forward_row(row));
        self.odd_part(a, false);
    }

    /// Slots to 256 times the coefficients of X, on one row.
    fn inverse_row(&self, row: &mut [Slot]) {
        for stage in (0..8).rev() {
            for (i, block) in row.chunks_mut(ROW >> stage).enumerate() {
                let w = self.psi[(512 - exponent((1 << stage) + i) / 2) % 512];
                let (low, high) = block.split_at_mut(ROW >> (stage + 1));
                low.iter_mut().zip(high).for_each(|(u, v)| (*u, *v) = (u.add(*v), u.sub(*v).mul(w)));
            }
        }
    }

    /// What encode gives for one row of values at all slot rows. A slot row and its conjugate add up to twice
    /// the first coordinate, and the rows of coefficients repeat along zeta_11 and with period two along
    /// zeta_7.
    pub fn encode_equal(&self, mut v: [Slot; ROW], power: &PiPower) -> Vec<i64> {
        self.inverse_row(&mut v);
        let (m, scale) = (power.norm as u64, inverse_p4(ROW as u64 / 2));
        let at = |j: usize| self.on_slot_rows[row(j / (2 * ROW), j / ROW % 2, 0)].mul(v[j % ROW]).0;
        let mut x: Vec<i64> = (0..8 * ROW).map(|j| centred(mul_p4(at(j), scale) % m, m)).collect();
        power.flatten_all(&mut x);
        (0..DEGREE).map(|j| x[(j / PART * 2 + j / ROW / 10 % 2) * ROW + j % ROW]).collect()
    }

    /// A short element modulo pi^e with these values at the slot rows. Other rows of v are not read.
    pub fn encode(&self, v: &[Slot], power: &PiPower) -> Vec<i64> {
        let mut a = vec![Slot(0, 0); DEGREE];
        for at in (0..60).map(|k| slot_row(k / 20, k % 20)) {
            let other = row(at / 60 + 2, at / 10 + 3, at + 5);
            for i in 0..ROW {
                a[at * ROW + i] = v[at * ROW + i];
                a[other * ROW + entry(exponent(i) * 257)] = v[at * ROW + i].conj();
            }
        }
        self.odd_part(&mut a, true);
        a.par_chunks_mut(ROW).for_each(|row| self.inverse_row(row));
        let (m, scale) = (power.norm as u64, inverse_p4(ROW as u64));
        assert!(a.iter().all(|x| x.1 % m == 0));
        let mut x: Vec<i64> = a.iter().map(|x| centred(mul_p4(x.0, scale) % m, m)).collect();
        power.flatten_all(&mut x);
        x
    }
}

#[cfg(test)]
mod tests;
