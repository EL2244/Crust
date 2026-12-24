//! The sums of the opening, term by term.
use crate::e::E;
use crate::e::cantor_point;
use crate::e::dot;
use crate::e::eq_eval;
use alloc::vec::Vec;

/// The count of terms of the ring switch.
const TERMS: usize = 64;

fn square_each(s: &mut [E]) {
    for i in 0..s.len() {
        s[i] = s[i].sq()
    }
}
/// The weights xi_0 to xi_63: xi_0 = 1 and xi_(i+1) = xi_i c^(2^i), where c is challenge i / 32.
fn scales(switch: &[E; 2]) -> Vec<E> {
    let (mut out, mut xi, mut step) = (Vec::new(), E::ONE, *switch);
    for i in 0..TERMS {
        out.push(xi);
        xi *= step[i / 32];
        step = [step[0].sq(), step[1].sq()]
    }
    out
}
/// The sum of X^z s_z.
fn packed(s: &[E]) -> E {
    let mut sum = E::ZERO;
    for j in 0..s.len() {
        sum = sum.mul_k(2) + s[s.len() - 1 - j]
    }
    sum
}
/// Returns `sum_(i<64) xi_i sum_z X^z frob^i(s_z)` for the slices `s`.
pub(super) fn switch_claim(switch: &[E; 2], slices: &[E]) -> E {
    let (mut s, mut sums) = (slices.to_vec(), Vec::new());
    for _ in 0..TERMS {
        sums.push(packed(&s));
        square_each(&mut s)
    }
    dot(&scales(switch), &sums)
}
/// Returns `RS(p)` for slices taken at `rho`: term i is `xi_i eq(frob^i(rho), p)`.
pub(super) fn switch_weight(switch: &[E; 2], rho: &[E], p: &[E]) -> E {
    let (mut rho, mut terms) = (rho.to_vec(), Vec::new());
    for _ in 0..TERMS {
        terms.push(eq_eval(&rho, p));
        square_each(&mut rho)
    }
    dot(&scales(switch), &terms)
}
/// The sum of the weights times the words from `at` on.
fn fold_row(rows: &[u64], at: usize, weights: &[E]) -> E {
    let mut sum = E::ZERO;
    for k in 0..weights.len() {
        sum += weights[k].mul_k(rows[at + k])
    }
    sum
}
/// Folds each of `count` rows of words by the weights, one for each word of a row.
pub(super) fn fold_words(rows: &[u64], count: usize, weights: &[E]) -> Vec<E> {
    let mut out = Vec::new();
    for i in 0..count {
        out.push(fold_row(rows, weights.len() * i, weights))
    }
    out
}
/// The product over b of `1 + p_b + p_b cm(x >> b)`, for at most 32 coordinates.
fn row_weight(x: u32, point: &[E]) -> E {
    let mut product = E::ONE;
    for b in 0..point.len() {
        product *= point[b].plus_one() + point[b].mul_k(cantor_point(x as u64 >> b))
    }
    product
}
/// The weight of the row at each position.
pub(super) fn row_weights(positions: &[u32], point: &[E]) -> Vec<E> {
    let mut out = Vec::new();
    for q in 0..positions.len() {
        out.push(row_weight(positions[q], point))
    }
    out
}
