//! The sums over the signers, one element at a time. A job takes all signers, or in public_side one signer.
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::keys::Key;
use crate::matrix::DEGREE;
#[cfg(not(feature = "gf128"))]
use crate::mldsa::CHALLENGE_BYTES;
use crate::mldsa::K;
use crate::mldsa::L;
use crate::mldsa::N;
#[cfg(not(feature = "gf128"))]
use crate::mldsa::Poly;
#[cfg(not(feature = "gf128"))]
use crate::mldsa::W1_BYTES;
#[cfg(not(feature = "gf128"))]
use crate::mldsa::ball::sample_in_ball;
use crate::primes::total;
#[cfg(not(feature = "gf128"))]
use crate::primes::w1_row;
use crate::run::Runner;
use crate::statement::Statement;
use crate::weights::plain::shift_table;
use crate::weights::plain::transform_table;
use alloc::vec;
use alloc::vec::Vec;

/// A sum of products over F that is not reduced. It holds 2^18 products of two values below q.
type Sum = [u64; fq::DEGREE];
/// Adds x w to the sum.
#[inline(always)]
fn add_scaled(sum: &mut Sum, x: u32, w: F) {
    for t in 0..fq::DEGREE {
        sum[t] += x as u64 * w.0[t] as u64
    }
}
/// The element that a sum stands for.
fn reduced(sum: &Sum) -> F {
    let mut x = [0; fq::DEGREE];
    for t in 0..fq::DEGREE {
        x[t] = (sum[t] % fq::Q as u64) as u32
    }
    F(x)
}
/// Adds w times row k of column m of a key, place by place.
fn add_row(sums: &mut [Sum], key: &Key, k: usize, m: usize, w: F) {
    for i in 0..N {
        add_scaled(&mut sums[i], key.value(k, m, i), w)
    }
}
/// Adds w X^k times row k of column m of a key, for each k.
fn add_column(sums: &mut [Sum], key: &Key, m: usize, w: F) {
    for k in 0..K {
        add_row(sums, key, k, m, w.times_power_of_x(k))
    }
}
/// For each place, the sum over signers j and rows k of `w[j]` X^k times the value in column m.
fn column_sums(st: Statement, w: &[F], m: usize) -> Vec<Sum> {
    let mut sums = vec![[0; fq::DEGREE]; N];
    for j in 0..st.count() {
        add_column(&mut sums, st.signer(j), m, w[j])
    }
    sums
}
/// The sum over places of the weight times the sum there.
fn weighed(weights: &[F], sums: &[Sum]) -> F {
    let mut all = F::ZERO;
    for i in 0..N {
        all = all + weights[i] * reduced(&sums[i])
    }
    all
}
/// The key side of step 4, for signer weights w and points of 8 coordinates.
///
/// Entry m < 5 is the sum over signers j, rows k and places i of `w[j]` X^k Om(i) Ahat_j`[k][m][i]`.
/// Entry 5 is the same sum over the rows that hold the transform of 2^13 t1. The second result is Om*.
pub fn key_side(st: Statement, w: &[F], rho: &[F], xu: &[F], run: &impl Runner) -> ([F; L + 1], F) {
    let om = transform_table(rho, xu);
    let a = spread!(run, L + 1, |m| weighed(&om, &column_sums(st, w, m)));
    ([a[0], a[1], a[2], a[3], a[4], a[5]], total(&om))
}

/// A sum of products over F' that is not reduced. It holds 2^22 products of two values below p.
type WideSum = [u128; fp::DEGREE];
/// The places of one job.
const PLACES: usize = 256;
/// Place x of a job. A key stores the places of one job side by side.
fn place(job: usize, x: usize) -> usize {
    32 * job + x % 32 + 512 * (x / 32)
}
/// Adds a w + b v to the sum.
#[inline(always)]
fn add_pair(sum: &mut WideSum, a: u64, w: Fp, b: u64, v: Fp) {
    for t in 0..fp::DEGREE {
        sum[t] += a as u128 * w.0[t] as u128 + b as u128 * v.0[t] as u128
    }
}
/// The element that a sum stands for.
fn narrowed(sum: &WideSum) -> Fp {
    let mut x = [0; fp::DEGREE];
    for t in 0..fp::DEGREE {
        x[t] = fp::reduce(sum[t])
    }
    Fp(x)
}
/// Adds w (a + X b) at the places of a job, for the matrix (a, b) of a key.
fn add_matrix(sums: &mut [WideSum], key: &Key, job: usize, w: Fp) {
    let v = w.times_x();
    for x in 0..PLACES {
        let t = place(job, x);
        add_pair(&mut sums[x], key.matrix_value(0, t), w, key.matrix_value(1, t), v)
    }
}
/// T at the places of a job.
fn matrix_sums(st: Statement, w: &[Fp], job: usize) -> Vec<WideSum> {
    let mut sums = vec![[0; fp::DEGREE]; PLACES];
    for j in 0..st.count() {
        add_matrix(&mut sums, st.signer(j), job, w[j])
    }
    sums
}
/// The sum of Om'(t) T`[t]` over the places of a job.
fn shifted(weights: &[Fp], sums: &[WideSum], job: usize) -> Fp {
    let mut all = Fp::ZERO;
    for x in 0..PLACES {
        all = all + weights[place(job, x)] * narrowed(&sums[x])
    }
    all
}
/// The sum of a list over F'.
fn wide_total(x: &[Fp]) -> Fp {
    let mut sum = Fp::ZERO;
    for i in 0..x.len() {
        sum = sum + x[i]
    }
    sum
}
/// The matrix side of step 5, S without the term U Er, for signer weights w and the point y = y' of 12 coordinates.
/// It is the sum over t of Om'(t) T`[t]`, where T is the sum over signers of w_j (a_j + X b_j).
pub fn matrix_side(st: Statement, w: &[Fp], y: &[Fp], rho: Fp, run: &impl Runner) -> Fp {
    let om = shift_table(y, rho);
    let parts = spread!(run, DEGREE / PLACES, |job| shifted(&om, &matrix_sums(st, w, job), job));
    wide_total(&parts)
}
/// A table of eq(point, j) that covers the slots in use.
pub fn ring_slots(point: &[F], _slots: usize) -> Vec<F> {
    fq::eq_table(point)
}
/// The same over F'.
pub fn digest_slots(point: &[Fp], _slots: usize) -> Vec<Fp> {
    fp::eq_table(point)
}

/// The sum over u of `eq[u] p[u]`.
#[cfg(not(feature = "gf128"))]
fn poly_at(p: &Poly, eq: &[F]) -> F {
    let mut sum = [0; fq::DEGREE];
    for u in 0..N {
        add_scaled(&mut sum, p[u], eq[u])
    }
    reduced(&sum)
}
/// The sum over k and u of `X^k eq[u] w1[k][u]`.
#[cfg(not(feature = "gf128"))]
fn high_bits_at(w1: &[u8; W1_BYTES], eq: &[F]) -> F {
    let mut sum = F::ZERO;
    for k in 0..K {
        sum = sum + poly_at(&w1_row(w1, k), eq).times_power_of_x(k)
    }
    sum
}
/// One signer's terms of cx and wx, before its weight.
#[cfg(not(feature = "gf128"))]
fn shown_at(challenge: &[u8; CHALLENGE_BYTES], w1: &[u8; W1_BYTES], eq: &[F]) -> Option<[F; 2]> {
    match sample_in_ball(challenge) {
        Some(c) => Some([poly_at(&c, eq), high_bits_at(w1, eq)]),
        None => None,
    }
}
/// The sum of the terms with their weights, if each signer has terms.
#[cfg(not(feature = "gf128"))]
fn with_weights(terms: &[Option<[F; 2]>], w: &[F]) -> Option<[F; 2]> {
    let (mut c, mut high) = (F::ZERO, F::ZERO);
    for j in 0..terms.len() {
        let term = terms[j];
        match term {
            Some(x) => (c, high) = (c + w[j] * x[0], high + w[j] * x[1]),
            None => return None,
        }
    }
    Some([c, high])
}
/// Returns `cx` and `wx`: the sums over slots `j` and coefficients `u` of `w[j] eq(xu, u)` times `c_j[u]`,
/// and times `sum_k X^k w1_j[k][u]`.
///
/// Here `challenges` holds each `c~_j`, `w1` each `w1_j` in w1Encode, and `w` the weights `eq(xs, j)`.
/// Returns None if SampleInBall reads past its limit on some `c~_j`.
#[cfg(not(feature = "gf128"))]
pub fn public_side(
    challenges: &[[u8; CHALLENGE_BYTES]],
    w1: &[[u8; W1_BYTES]],
    w: &[F],
    xu: &[F],
    run: &impl Runner,
) -> Option<[F; 2]> {
    let eq = fq::eq_table(xu);
    let terms = spread!(run, w1.len(), |j| shown_at(&challenges[j], &w1[j], &eq));
    with_weights(&terms, w)
}
