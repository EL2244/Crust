//! The weights and sums, one element at a time.
use super::power_sum;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::matrix::DEGREE;
use crate::mldsa::N;
use crate::mldsa::ntt_point;
use alloc::vec::Vec;

/// The product over b of `1 - xu_b + xu_b zeta^(2^b)`.
fn point_weight(xu: &[F], zeta: u32) -> F {
    let (mut product, mut square) = (F::ONE, zeta);
    for b in 0..xu.len() {
        product = product * (F::ONE - xu[b] + xu[b].scale(square));
        square = fq::mulq(square, square)
    }
    product
}
/// The table of `Om(i) = eq(rho, i) prod_b (1 - xu_b + xu_b zeta_i^(2^b))` for `i < 256`. Rho has 8 coordinates.
pub fn transform_table(rho: &[F], xu: &[F]) -> Vec<F> {
    let (eq, mut table) = (fq::eq_table(rho), Vec::with_capacity(N));
    for i in 0..N {
        table.push(eq[i] * point_weight(xu, ntt_point(i)))
    }
    table
}
/// The power `x^(2^k)`.
fn squared(x: Fp, k: usize) -> Fp {
    let mut square = x;
    for _ in 0..k {
        square = square * square
    }
    square
}
/// The table of Om'(t) for `t < 4096`, at a point y of 12 coordinates. Om'(0) is the sum over x of `eq(y, x) rho^x`,
/// and `Om'(t + 1) = rho Om'(t) - (rho^4096 + 1) eq(y, 4095 - t)`.
pub fn shift_table(y: &[Fp], rho: Fp) -> Vec<Fp> {
    let (eq, wrap) = (fp::eq_table(y), squared(rho, 12) + Fp::ONE);
    let (mut table, mut next) = (Vec::with_capacity(DEGREE), power_sum(y, rho));
    for t in 0..DEGREE {
        table.push(next);
        next = rho * next - wrap * eq[DEGREE - 1 - t]
    }
    table
}
/// The six bytes of ct from byte `at` on as an integer, with zeros past the end.
fn six_bytes(ct: &[u8], at: usize) -> u64 {
    let mut word = 0;
    for i in 0..6 {
        if at + i < ct.len() {
            word |= (ct[at + i] as u64) << (8 * i)
        }
    }
    word
}
/// The `bits` bits of ct from bit `at` on, times `2^(41 - bits)`, modulo p. They lie in six bytes.
fn field(ct: &[u8], at: usize, bits: usize) -> u64 {
    let value = six_bytes(ct, at / 8) >> (at % 8) & ((1 << bits) - 1);
    (value << (fp::BITS as usize - bits)) % fp::P
}
/// The sum over the fields v of ciphertext i of `rho^v (2^o1 c1[v] + X 2^o2 c2[v])`, for fields of `kept` bits.
pub fn fields_at(ct: &[u8], kept: [usize; 2], i: usize, rho: Fp) -> Fp {
    let mut sum = Fp::ZERO;
    for j in 0..DEGREE {
        let at = (DEGREE * i + DEGREE - 1 - j) * (kept[0] + kept[1]);
        let (first, second) = (field(ct, at, kept[0]), field(ct, at + kept[0], kept[1]));
        sum = sum * rho + Fp::base(first) + Fp::base(second).times_x()
    }
    sum
}
