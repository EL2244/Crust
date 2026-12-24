//! The sums of the opening, eight terms at a time.
use crate::e::E;
use crate::e::cantor_point;
use crate::e::mul_k;
use crate::lanes::Best;
use crate::lanes::Lanes;
use alloc::vec::Vec;
use core::array::from_fn;

/// Term i reads the slices' polynomial at the `2^i`-th root of X, which is `X^(2^(64 - i))`.
pub(super) fn switch_claim(switch: &[E; 2], slices: &[E]) -> E {
    // Entry j is X^(2^j). One run of Horner's rule gives the polynomial's values at eight of them.
    let mut points = [2; 64];
    for j in 1..64 {
        points[j] = mul_k(points[j - 1], points[j - 1])
    }
    let mut at = [E::ZERO; 64];
    for (x, out) in points.as_chunks().0.iter().zip(at.as_chunks_mut().0) {
        let step = |s: Best, v: &E| s.mul_k(x).add(Best::splat(*v));
        slices.iter().rev().fold(Best::splat(E::ZERO), step).store(out)
    }
    (1..64).rev().fold(E::ZERO, |sum, i| switch[(i - 1) / 32] * (sum + at[64 - i]).sq()) + at[0]
}
/// Up to eight elements in lanes, with `spare` in the lanes after them.
fn eights(x: &[E], spare: E) -> Vec<Best> {
    let eight = |c: &[E]| Best::load(&from_fn(|k| c.get(k).copied().unwrap_or(spare)));
    x.chunks(8).map(eight).collect()
}
pub(super) fn switch_weight(switch: &[E; 2], rho: &[E], p: &[E]) -> E {
    // Lane k of a vector holds coordinate k. Spare lanes hold 0 for rho and 1 for 1 + p, so their factors are 1.
    let p: Vec<E> = p.iter().map(|x| x.plus_one()).collect();
    let (mut rho, p) = (eights(rho, E::ZERO), eights(&p, E::ONE));
    let (mut parts, mut scales, mut step) = ([[E::ZERO; 8]; 64], [E::ONE; 64], *switch);
    for (i, part) in parts.iter_mut().enumerate() {
        let factors = rho.iter().zip(&p).map(|(a, b)| a.add(*b));
        factors.reduce(Best::mul).unwrap_or(Best::splat(E::ONE)).store(part);
        rho.iter_mut().for_each(|x| *x = x.sq());
        if i > 0 {
            scales[i] = scales[i - 1] * step[(i - 1) / 32];
            step = step.map(E::sq)
        }
    }
    // Here a lane holds one term i, and the product runs over that term's eight parts.
    let terms = parts.as_chunks::<8>().0.iter().zip(scales.as_chunks().0);
    let term = |(parts, scales): (&[[E; 8]; 8], _)| {
        (0..8).fold(Best::load(scales), |a, k| a.mul(Best::load(&parts.map(|x| x[k]))))
    };
    terms.map(term).fold(Best::splat(E::ZERO), Best::add).total()
}
pub(super) fn fold_words(rows: &[u64], count: usize, weights: &[E]) -> Vec<E> {
    let lanes = eights(weights, E::ZERO);
    let fold = |row: &[u64]| {
        let (mut sum, (eights, rest)) = (Best::empty_k(), row.as_chunks());
        let last = from_fn(|k| rest.get(k).copied().unwrap_or(0));
        for (k, w) in eights.iter().chain([&last]).zip(&lanes) {
            Best::add_prod_k(&mut sum, *w, k)
        }
        Best::reduce_k(sum).total()
    };
    rows.chunks_exact(weights.len()).take(count).map(fold).collect()
}
pub(super) fn row_weights(positions: &[u32], point: &[E]) -> Vec<E> {
    let eight = |x: &[u32]| {
        // The code's point one variable up is w^2 + w, since cm(x >> 1) = cm(x)^2 + cm(x).
        let mut w = from_fn(|k| x.get(k).map_or(0, |x| cantor_point((*x).into())));
        let factors = point.iter().map(|p| {
            let f = Best::splat(*p).mul_k(&w).add(Best::splat(p.plus_one()));
            let square = Best::sq_k(&w);
            w = from_fn(|k| w[k] ^ square[k]);
            f
        });
        let mut rows = [E::ONE; 8];
        factors.reduce(Best::mul).unwrap_or(Best::splat(E::ONE)).store(&mut rows);
        rows
    };
    positions.chunks(8).flat_map(eight).take(positions.len()).collect()
}
