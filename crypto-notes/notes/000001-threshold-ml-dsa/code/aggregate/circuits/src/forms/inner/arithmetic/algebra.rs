//! Small algebra over the context that the steps of the arithmetic table share: constants, negations, eq at
//! an integer, eq tables, dot products, tensor tables and their folds, and bit vectors of integers.

use super::*;

/// The constant 1 or 0.
pub(super) fn k<C: Ctx>(c: &C, b: bool) -> C::V {
    if b { c.one() } else { c.zero() }
}
/// 1 + x for each coordinate x.
pub(super) fn nots<C: Ctx>(c: &C, p: &[C::V]) -> Vec<C::V> {
    p.iter().map(|x| not(c, x)).collect()
}
/// eq(p, x) for the integer x.
pub(super) fn eq_at<C: Ctx>(c: &mut C, p: &[C::V], x: usize) -> C::V {
    let f: Vec<C::V> =
        p.iter().enumerate().map(|(i, r)| if x >> i & 1 == 1 { r.clone() } else { not(c, r) }).collect();
    c.prod(&f)
}
/// The eq table of p, low index bit first.
pub(super) fn eq_tab<C: Ctx>(c: &mut C, p: &[C::V]) -> Vec<C::V> {
    c.eq_wires(p)
}
/// The sum of the products of a and b.
pub(super) fn dot<C: Ctx>(c: &mut C, a: &[C::V], b: &[C::V]) -> C::V {
    c.dot(a, b)
}
/// The table of prod_k (f[k].0 if bit k of x is 0, else f[k].1).
pub(super) fn tensor<C: Ctx>(c: &mut C, f: &[(C::V, C::V)]) -> Vec<C::V> {
    let mut t = vec![f[0].0.clone(), f[0].1.clone()];
    for (z, o) in &f[1..] {
        let n = t.len();
        t = c.each("tensor", 2 * n, |c, i| c.mul(&t[i % n], if i < n { z } else { o }))
    }
    t
}
/// sum_x t(x) v[x] for a tensor t given by tables over consecutive groups of four index bits, v padded with
/// zeros: one dot product for each 16 entries.
pub(super) fn fold16<C: Ctx>(c: &mut C, site: &'static str, mut v: Vec<C::V>, tabs: &[Vec<C::V>]) -> C::V {
    for t in tabs {
        let n = t.len();
        v = c.each(site, v.len().div_ceil(n), |c, i| {
            let x = &v[i * n..v.len().min(i * n + n)];
            c.dot(&t[..x.len()], x)
        })
    }
    assert_eq!(v.len(), 1);
    v.pop().unwrap()
}
/// The eq tables of each group of four coordinates of p.
pub(super) fn eq_tabs<C: Ctx>(c: &mut C, p: &[C::V]) -> Vec<Vec<C::V>> {
    p.chunks(4).map(|q| eq_tab(c, q)).collect()
}
/// p filled with z to n coordinates.
pub(super) fn pad<V: Clone>(p: &[V], n: usize, z: &V) -> Vec<V> {
    let mut q = p.to_vec();
    q.resize(n, z.clone());
    q
}
/// The low n bits of x as constants.
pub(super) fn bits<C: Ctx>(c: &C, x: usize, n: usize) -> Vec<C::V> {
    (0..n).map(|j| k(c, x >> j & 1 == 1)).collect()
}
/// The bit weights 2^l of a word, l below 64.
pub(super) fn k64_bits<C: Ctx>(c: &C) -> Vec<C::V> {
    (0..64).map(|s| c.ck(1u64 << s)).collect()
}
