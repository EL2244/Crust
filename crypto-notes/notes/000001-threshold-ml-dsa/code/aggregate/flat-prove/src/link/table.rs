//! Proves the table claims by the EqR rounds, moraine-flat.md, section 5, step 9 and section 7, step 9.
//! Each sum is eq(point, x) times a product of A tables, and the rounds bind its lowest coordinate first.
use super::Acc;
use super::mul;
use crate::writer::Writer;
use crate::writer::from_engine;
use crate::writer::to_engine;
use aggregate_simd::isa::*;
use engine::boolean::arr::map;
use engine::boolean::field::E;
use engine::boolean::field::ED;
use engine::boolean::field::eq_table;
use engine::boolean::simd::E8;
use engine::boolean::simd::mulx8;
use engine::boolean::transcript::Challenger;
use engine::lattice::claims::TableClaim;
use engine::lattice::pool::Scratch;
use flat_verify::link::merge;
use rayon::prelude::*;
use std::array::from_fn;

#[cfg(not(feature = "gf128"))]
mod sides;
#[cfg(not(feature = "gf128"))]
pub use sides::*;

#[cfg(not(feature = "gf192"))]
mod held;
#[cfg(not(feature = "gf192"))]
pub use held::prove;

/// A round polynomial's values at 0, 1, infinity, X and X + 1, with X the element of `K`.
/// A polynomial of degree 2 needs the first three alone.
type Values<T> = [T; 5];

/// The line through `low` at 0 and `high` at 1, taken at `r`.
#[inline(always)]
fn fold(low: E8, high: E8, r: E8) -> E8 {
    low.add(mul(low.add(high), r))
}
/// The values of a product of two lines, each given at 0 and 1.
#[inline(always)]
fn product(a: [E8; 2], b: [E8; 2]) -> Values<E8> {
    let times_x = |v: E8| E8(map(v.0, mulx8));
    let (p0, p1) = (mul(a[0], b[0]), mul(a[1], b[1]));
    let top = mul(a[0].add(a[1]), b[0].add(b[1]));
    let s = p0.add(p1);
    let at_x = p0.add(times_x(s.add(top).add(times_x(top))));
    [p0, p1, top, at_x, at_x.add(s)]
}
/// Adds `w` times the product of A lines to the sums.
#[inline(always)]
fn add<const A: usize>(sums: &mut Values<Acc>, low: &[E8; A], high: &[E8; A], w: E8) {
    let first = [mul(low[0], w), mul(high[0], w)];
    if A == 2 {
        sums[0].add(first[0], low[1]);
        sums[1].add(first[1], high[1]);
        sums[2].add(first[0].add(first[1]), low[1].add(high[1]))
    } else {
        let a = product(first, [low[1], high[1]]);
        let b = product([low[2], high[2]], [low[3], high[3]]);
        for i in 0..5 {
            sums[i].add(a[i], b[i])
        }
    }
}
/// Reduces the sums, adds their lanes and scales them.
fn total(sums: Values<Acc>, scale: E) -> Values<E> {
    sums.map(|s| s.reduce().hsum() * scale)
}
/// Sends c1 to cA of the blocks' sum, as EqR_A reads them, and draws the challenge.
fn send<const A: usize>(tr: &mut Writer, blocks: &[Values<E>]) -> E {
    let t: Values<E> = from_fn(|i| blocks.iter().map(|b| b[i]).sum());
    if A == 2 {
        tr.write_all(&[t[0] + t[1] + t[2], t[2]])
    } else {
        // Interpolates the coefficients from the values at 0, 1, infinity, X and X + 1.
        let x = to_engine(flat_verify::e::E::from_k(2));
        let (c4, x4, x1) = (t[2], x.sqr().sqr(), x + E::ONE);
        let at_x = (t[3] + t[0] + c4 * x4) * x.inv();
        let d = at_x + (t[4] + t[0] + c4 * (x4 + E::ONE)) * x1.inv();
        let c1 = t[0] + t[1] + c4 + d;
        let c3 = (at_x + c1 + d * x) * (x * x1).inv();
        tr.write_all(&[c1, d + c3, c3, c4])
    }
    tr.challenge()
}
/// eq(point, x) for the first 8 `vectors` values of x, in vectors of eight, and zero past the cube.
fn weights(point: &[E], vectors: usize) -> Vec<E8> {
    let (low, high) = point.split_at(point.len().min(3));
    let mut lanes = eq_table(low);
    lanes.resize(8, E::ZERO);
    let lanes = E8::load_aos(&lanes);
    eq_table(high).iter().take(vectors).map(|h| mul(lanes, E8::splat(*h))).collect()
}
/// The entries at even and at odd places of sixteen in a row, split into two vectors.
#[inline(always)]
fn split<const A: usize>(a: &[E8; A], b: &[E8; A]) -> ([E8; A], [E8; A]) {
    let even = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
    let odd = _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15);
    let (mut low, mut high) = (*a, *a);
    for t in 0..A {
        for l in 0..ED {
            low[t].0[l] = _mm512_permutex2var_epi64(a[t].0[l], even, b[t].0[l]);
            high[t].0[l] = _mm512_permutex2var_epi64(a[t].0[l], odd, b[t].0[l])
        }
    }
    (low, high)
}
/// Folds each table of a pair of even and odd vectors at `r`.
#[inline(always)]
fn fold_all<const A: usize>(pair: &[[E8; A]], r: E8) -> [E8; A] {
    let mut out = pair[0];
    for t in 0..A {
        out[t] = fold(pair[0][t], pair[1][t], r)
    }
    out
}
/// Binds `point[..bits - keep]` in each run, for a point of `bits` coordinates, and returns each run's last vector.
/// Each run holds an even number of vectors and stands for 2^bits entries, those past its end equal to `rest`.
/// Whole pairs of vectors past the end add only a constant to a round's polynomial, which is not sent.
/// So they are skipped, and only an odd last vector is paired with `rest`. Run i takes the weight `outer[i]`.
fn bind<const A: usize>(
    tr: &mut Writer,
    mut runs: Vec<&mut [[E8; A]]>,
    outer: &[E],
    rest: [E8; A],
    point: &mut [E],
    keep: usize,
) -> Vec<[E8; A]> {
    let bits = point.len();
    let longest = runs.iter().map(|run| run.len()).max().unwrap_or(0);
    let mut last = None;
    for k in 0..bits - keep {
        // After a round a run holds pairs of even and odd places. The next pass folds them, splits again and sums.
        let folded = |len: usize| len.div_ceil(1 << k);
        let w = weights(&point[k + 1..bits], folded(longest).div_ceil(2));
        let pass = |(run, scale): (&mut &mut [[E8; A]], &E)| {
            let (mut sums, folded) = ([Acc::new(); 5], folded(run.len()));
            for (j, w) in w.iter().enumerate().take(folded.div_ceil(2)) {
                let (low, high) = match last {
                    None => split(&run[2 * j], &run[2 * j + 1]),
                    Some(r) if 2 * j + 1 < folded => {
                        split(&fold_all(&run[4 * j..], r), &fold_all(&run[4 * j + 2..], r))
                    }
                    Some(r) => split(&fold_all(&run[4 * j..], r), &rest),
                };
                add(&mut sums, &low, &high, *w);
                (run[2 * j], run[2 * j + 1]) = (low, high)
            }
            total(sums, *scale)
        };
        let sums: Vec<_> = runs.par_iter_mut().zip(outer).map(pass).collect();
        point[k] = send::<A>(tr, &sums);
        last = Some(E8::splat(point[k]))
    }
    let r = last.expect("at least one round");
    runs.iter().map(|run| fold_all(run, r)).collect()
}
/// Binds all coordinates of one run, and returns the tables' values at the point.
fn bind_all<const A: usize>(tr: &mut Writer, run: &mut [[E8; A]], rest: [E8; A], point: &mut [E]) -> [E; A] {
    bind(tr, vec![run], &[E::ONE], rest, point, 0)[0].map(|v| v.to_array()[0])
}
/// The point tp' at which the rounds start, and Bottom's weight rb_b of each leaf of a nibble.
fn start(c: &TableClaim) -> (Vec<E>, [E8; 4]) {
    let for_verifier = |p: &[E]| p.iter().map(|x| from_engine(*x)).collect::<Vec<_>>();
    // At a zero dn_k the verifier refuses whatever follows, and the caller tries another salt.
    let merged = merge(&for_verifier(&c.tau), &for_verifier(&c.r), from_engine(c.value));
    let point = merged.map_or(c.tau.clone(), |m| m.0.into_iter().map(to_engine).collect());
    (point, from_fn(|b| E8::splat(c.rs[b])))
}
/// Sends x_0 to x_3, so that 1 + rb_b x_b is each leaf's factor, and prepends the two challenges nu to the point.
fn join_leaves(tr: &mut Writer, c: &TableClaim, factors: [E; 4], point: &mut Vec<E>) {
    let x: [E; 4] = from_fn(|b| (factors[b] + E::ONE) * c.rs[b].inv());
    tr.write_whole(&x);
    point.splice(0..0, tr.challenges(2));
}
