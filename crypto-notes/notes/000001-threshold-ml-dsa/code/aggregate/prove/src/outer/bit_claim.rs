//! The prover's side of the ring switch (moraine-tree.md, section 2, step 2), with the items of the
//! circuits crate's module of the same name.
pub use circuits::outer::bit_claim::*;

use crate::outer::field::*;

use crate::outer::simd::*;

use rayon::prelude::*;

use crate::outer::bit_linear::LinMap;

/// Horner steps that share one challenge.
const RS_STEP: usize = 64 / RS_CHALS;

/// Tables that the opening's first rounds take from the switch.
pub struct BitAux {
    /// `part[k][8 j + zb]` holds the slices of the block whose top k index bits are j, weighted by eq over the lower
    /// coordinates alone.
    pub part: Vec<Vec<E8>>,
}

/// The round polynomial of one sumcheck round on m f: its values at 0 and at the sum of both halves.
pub(crate) fn round_poly(m: &[E8], f: &[E8]) -> [E; 2] {
    let (mut a, mut b) = (E8W::zero(), E8W::zero());
    for (m, f) in m.as_chunks::<16>().0.iter().zip(f.as_chunks::<16>().0.iter()) {
        for i in 0..8 {
            a += m[i].mul_wide(f[i]);
            b += (m[i] + m[8 + i]).mul_wide(f[i] + f[8 + i])
        }
    }
    [a.reduce().hsum(), b.reduce().hsum()]
}

/// The switch's map as a linear map: the Horner sum of the 64 Frobenius powers under the challenges.
pub fn phi(cl: &BitClaim<E>) -> LinMap {
    let g: Vec<_> = cl.c.iter().map(|&x| E8::splat(x)).collect();
    let img: Vec<_> = (0..8 * ED)
        .into_par_iter()
        .map(|k| {
            let x = LinMap::basis(k);
            (1..64).rev().fold(x, |a, i| g[(i - 1) / RS_STEP] * a.sq_wide().reduce() + x)
        })
        .collect();
    LinMap::from_images(&img)
}

/// `out[y]` = map(eq(r, y)), or `out[y]` plus that.
pub(crate) fn map_eq(map: &LinMap, r: &[E], out: &mut [E8], add: bool) {
    assert!(r.len() >= 5 && out.len() == 1 << (r.len() - 3));
    let n = r.len().min(9);
    let (lo, hi) = (pack(&eq_table(&r[..n])), eq_table(&r[n..]));
    out.par_chunks_mut(lo.len()).zip(hi.par_iter()).for_each(|(o, &h)| {
        let h = E8::splat(h);
        for (o, l) in o.as_chunks_mut::<4>().0.iter_mut().zip(lo.as_chunks::<4>().0.iter()) {
            let v = map.apply_n([l[0] * h, l[1] * h, l[2] * h, l[3] * h]);
            for i in 0..4 {
                o[i] = if add { o[i] + v[i] } else { v[i] }
            }
        }
    });
}

/// `g[(j << k) + j']` = sum_y A(y, j) W(y, j'), where j and j' are values of the top k index bits. The opening's first k
/// rounds need A through this table alone.
pub fn gram(cl: &BitClaim<E>, aux: &BitAux, map: &LinMap, k: usize) -> Vec<E> {
    assert!(
        aux.part.get(k).is_some_and(|p| !p.is_empty()),
        "no table for a first level that folds {k} variables"
    );
    let top = eq_table(&cl.rho[cl.rho.len() - k..]);
    let x: Vec<K8> =
        (0..8).map(|b| K8::from_array(crate::outer::arr::from_fn(|i| 1u64 << (8 * b + i)))).collect();
    (0..1usize << (2 * k))
        .into_par_iter()
        .with_min_len(4)
        .map(|i| {
            let (e, s) = (E8::splat(top[i >> k]), &aux.part[k][8 * (i & ((1 << k) - 1))..][..8]);
            let mut a = E8W::zero();
            for h in 0..2 {
                let v = map.apply_n::<4>(crate::outer::arr::from_fn(|b| e * s[4 * h + b]));
                for b in 0..4 {
                    a += v[b].mul_k_wide(x[4 * h + b])
                }
            }
            a.reduce().hsum()
        })
        .collect()
}

/// `out[y]` = A~(y, r), or `out[y]` plus that, with r the coordinates of the top r.len() variables, lowest first.
pub fn folded_weights(cl: &BitClaim<E>, map: &LinMap, r: &[E], out: &mut [E8], add: bool) {
    let n = cl.rho.len() - r.len();
    let (top, er) = (eq_table(&cl.rho[n..]), eq_table(r));
    let img: Vec<_> = (0..8 * ED)
        .into_par_iter()
        .map(|k| {
            let x = LinMap::basis(k);
            top.iter()
                .zip(&er)
                .fold(E8W::zero(), |a, (&t, &e)| a + map.apply(x * E8::splat(t)).mul_wide(E8::splat(e)))
                .reduce()
        })
        .collect();
    map_eq(&LinMap::from_images(&img), &cl.rho[..n], out, add)
}
