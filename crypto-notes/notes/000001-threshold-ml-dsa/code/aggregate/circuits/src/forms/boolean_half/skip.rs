//! The univariate skip of the zerocheck (aggregate-inner-proof.md, section 8): the polynomial G of degree at
//! most 126 that is zero on the 64 points f8(0..64) and takes the prover's 63 values above them, and the
//! Lagrange weights lag of the 64 points at the skip challenge, which the closing rounds read.

use crate::outer::context::Ctx;
use crate::outer::field::*;

/// What_k(zeta) for k = 0..=n, with What_0 = zeta and What_(k+1) = step_k (What_k^2 + What_k): the subspace
/// polynomials of the skip's steps at zeta.
pub(super) fn what_at<C: Ctx>(c: &mut C, zeta: &C::V, n: usize) -> Vec<C::V> {
    let sk = crate::outer::kernels::skip();
    let mut w = vec![zeta.clone()];
    for k in 0..n {
        let s = c.sq(&w[k]);
        let t = c.add(&s, &w[k]);
        w.push(c.scale(&t, E::from_k(sk.step[k])))
    }
    w
}
/// G at the point whose What values are w: the polynomial of degree at most 126 that is zero on f8(0..64) and
/// takes the values g on f8(64..127).
#[expect(clippy::needless_range_loop, reason = "k also gives the shift h << (k + 1) into the skip table")]
pub(super) fn skip_eval<C: Ctx>(c: &mut C, g: &[C::V], w: &[C::V]) -> C::V {
    let sk = crate::outer::kernels::skip();
    let mut v = g.to_vec();
    // The sum of the 63 values is a dot product with ones, so that it makes no long row.
    let ones = vec![c.one(); g.len()];
    v.push(c.dot(g, &ones));
    assert!(v.len() == 64);
    for k in 0..6 {
        let p = core::mem::take(&mut v);
        v = c.each("skip fold", p.len() / 2, |c, h| {
            let f = c.add(&w[k], &c.ck(1 ^ sk.what[k][64 + (h << (k + 1))]));
            let t = c.mul(&f, &c.add(&p[2 * h], &p[2 * h + 1]));
            c.add(&p[2 * h + 1], &t)
        });
    }
    c.mul(&v[0], &w[6])
}
/// The Lagrange weights of the points f8(0..64) at the point whose What values are w, in the order of the
/// points.
pub(crate) fn lagrange_from<C: Ctx>(c: &mut C, w: &[C::V]) -> Vec<C::V> {
    let sk = crate::outer::kernels::skip();
    let f = |c: &C, k: usize, z: usize| c.add(&w[k], &c.ck(1 ^ sk.what[k][z]));
    let mut p = vec![f(c, 5, 0), f(c, 5, 32)];
    for k in (0..5).rev() {
        let q = core::mem::take(&mut p);
        let lo = c.each("lagrange", q.len(), |c, h| {
            let x = f(c, k, h << (k + 1));
            c.mul(&q[h], &x)
        });
        p = lo.iter().zip(&q).flat_map(|(l, q)| [l.clone(), c.add(l, q)]).collect();
    }
    p
}
