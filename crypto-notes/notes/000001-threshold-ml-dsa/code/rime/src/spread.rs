//! The tests Short and Spread on clear responses. They run on secrets at a signer, with no branch on them, and on
//! public values at the coordinator.
use crate::arith::conj;
use crate::arith::isqrt;
use crate::arith::mul_sparse;
use crate::fips::Poly;
use crate::params::Level;
use crate::wipe::Wiped;
use core::hint::black_box;

fn outside_poly(p: &Poly, bound: i64) -> i64 {
    let mut o = 0i64;
    for i in 0..256 {
        let x = p[i] as i64;
        o |= bound.wrapping_sub(x) | bound.wrapping_add(x);
    }
    o
}

/// 1 if each coefficient is at most bound in size, else 0.
pub(crate) fn within(v: &[Poly], bound: i64) -> u8 {
    let mut o = 0i64;
    for l in 0..v.len() {
        o |= outside_poly(&v[l], bound);
    }
    1 ^ (black_box(o) as u64 >> 63) as u8
}

/// Short on a response z and its residue, at a rank with the variance v: 1 if it holds, else 0.
pub(crate) fn short(v: u64, z: &[Poly], res: &[Poly]) -> u8 {
    within(z, isqrt(1058 * v) as i64) & within(res, isqrt(529 * v / 16) as i64 + 4096)
}

/// The sums of conj(c) z and of conj(c) res over the responses so far, and their number.
pub(crate) struct Sums {
    one: Wiped<Vec<[i64; 256]>>,
    two: Wiped<Vec<[i64; 256]>>,
    count: Wiped<u64>,
}

fn add_masked(row: &mut [i64; 256], p: &Poly, mask: i64) {
    for i in 0..256 {
        row[i] = row[i].wrapping_add(p[i] as i64 & mask);
    }
}

/// Adds c x where the mask is all ones. Values below 2^25 in size keep each product inside 32 bits.
fn add_rows(u: &mut [[i64; 256]], c: &Poly, x: &[Poly], mask: i64) {
    let mut product = Wiped::new([0; 256]);
    for l in 0..x.len() {
        *product.0 = mul_sparse(c, &x[l]);
        add_masked(&mut u[l], &product.0, mask);
    }
}

fn square_row(row: &[i64; 256]) -> u128 {
    let mut s = 0u128;
    for i in 0..256 {
        s += (row[i] as i128 * row[i] as i128) as u128;
    }
    s
}

fn square(u: &[[i64; 256]]) -> u128 {
    let mut s = 0u128;
    for l in 0..u.len() {
        s += square_row(&u[l]);
    }
    s
}

impl Sums {
    /// No response yet.
    pub(crate) fn new(level: &Level) -> Self {
        let (one, two) = (Wiped::new(vec![[0; 256]; level.l]), Wiped::new(vec![[0; 256]; level.k]));
        Self { one, two, count: Wiped::new(0) }
    }

    /// Adds a response if take is 1, and nothing if take is 0.
    pub(crate) fn add(&mut self, c: &Poly, z: &[Poly], res: &[Poly], take: u8) {
        let (back, mask) = (conj(c), black_box(0i64.wrapping_sub(take as i64)));
        add_rows(&mut self.one.0, &back, z, mask);
        add_rows(&mut self.two.0, &back, res, mask);
        *self.count.0 += take as u64;
    }

    /// Spread at a rank with the variance v: each squared sum is at most 6/5 of its mean. A residue also holds the
    /// rounding of the commitment, of variance 2^26 / 12. Only this result shows.
    pub(crate) fn holds(&self, level: &Level, v: u64) -> bool {
        let (count, v) = (*self.count.0 as u128, v as u128);
        let one = (6 * 256 * level.tau * level.l).div_ceil(5) as u128;
        let two = (6 * 256 * level.tau * level.k).div_ceil(5) as u128;
        (square(&self.one.0) <= one * count * 32 * v) & (square(&self.two.0) <= two * count * (v + 5_592_406))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fips::sample_in_ball;
    use crate::params::{Row, Suite};

    /// count polynomials of the given size, with signs from a hash.
    fn signs(seed: u8, count: usize, size: f64) -> Vec<Poly> {
        let mut bits = vec![0; 256 * count];
        crate::hash::shake256(&[seed], &mut bits);
        bits.chunks(256)
            .map(|b| core::array::from_fn(|i| size as i32 * (1 - 2 * (b[i] & 1) as i32)))
            .collect()
    }

    #[test]
    fn short_holds_up_to_each_bound() {
        let v = 240_400_000;
        let (b1, b2) = (isqrt(1058 * v) as i32, isqrt(529 * v / 16) as i32 + 4096);
        for sign in [1, -1] {
            assert_eq!(short(v, &[[sign * b1; 256]], &[[sign * b2; 256]]), 1);
            assert_eq!(short(v, &[[sign * (b1 + 1); 256]], &[[0; 256]]), 0);
            assert_eq!(short(v, &[[0; 256]], &[[sign * (b2 + 1); 256]]), 0);
        }
    }

    #[test]
    fn spread_passes_the_honest_variance_and_refuses_a_wider_one() {
        let (level, v) = (Row::find(Suite::Open65, 2, 3).unwrap().level, 240_400_000u64);
        let (one, two) = ((32.0 * v as f64).sqrt(), (v as f64 + 5_592_406.0).sqrt());
        let holds = |a: f64, b: f64, take: u8| {
            let mut sums = Sums::new(&level);
            for m in 0..4 {
                sums.add(&sample_in_ball(&[m; 48], 49), &signs(m, 5, one), &signs(m + 4, 6, two), 1);
            }
            sums.add(&sample_in_ball(&[4; 48], 49), &signs(8, 5, a * one), &signs(9, 6, b * two), take);
            sums.holds(&level, v)
        };
        assert!(holds(1.0, 1.0, 1) && !holds(2.0, 1.0, 1) && !holds(1.0, 2.0, 1) && holds(2.0, 2.0, 0));
    }
}
