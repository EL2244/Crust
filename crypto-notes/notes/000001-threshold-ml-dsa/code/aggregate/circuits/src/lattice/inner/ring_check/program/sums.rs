//! The terms and short programs that the equations are written with. Each program makes rows through the
//! recorder, in loops that its site names.

use super::*;

/// The constant 1.
pub(super) fn one() -> Fv {
    Fv::Konst(F::ONE)
}
/// The term x.
pub(super) fn s1(x: Fv) -> Term {
    Term::Scal(F::ONE, x)
}
/// The term k x, for k in F_q.
pub(super) fn sk(k: u32, x: Fv) -> Term {
    Term::Scal(F::from(k), x)
}
/// The term a b.
pub(super) fn pr(a: Fv, b: Fv) -> Term {
    Term::Prod(a, b)
}
/// The row 1 - x.
pub(super) fn one_minus(c: &mut Rec, x: Fv) -> Fv {
    c.row(&[s1(one()), minus(x)])
}
/// The eq table of pts as rows, coordinate k for bit k. Each coordinate doubles the table with (1 - x_k) e
/// and x_k e, in two loops.
pub(super) fn eq_rows(c: &mut Rec, site: &'static str, pts: &[Fv]) -> Vec<Fv> {
    let mut t = vec![one()];
    for (k, x) in pts.iter().enumerate() {
        let om = one_minus(c, *x);
        let (lo, hi): (Vec<Fv>, Vec<Fv>) = if k == 0 {
            (vec![om], vec![*x])
        } else {
            (
                c.each(site, t.len(), |c, i| c.row(&[pr(om, t[i])])),
                c.each(site, t.len(), |c, i| c.row(&[pr(*x, t[i])])),
            )
        };
        t = [lo, hi].concat();
    }
    t
}
/// The product of xs as a chain of product rows, in one loop.
pub(super) fn chain(c: &mut Rec, site: &'static str, xs: &[Fv]) -> Fv {
    let mut a = xs[0];
    let _: Vec<Fv> = c.each(site, xs.len() - 1, |c, i| {
        a = c.row(&[pr(a, xs[i + 1])]);
        a
    });
    a
}
/// The check lhs - rhs = 0.
pub(super) fn eq_check(c: &mut Rec, mut lhs: Vec<Term>, rhs: Fv) {
    lhs.push(minus(rhs));
    c.check(&lhs)
}
/// x^0 to x^(n-1): the constant 1, x, then product rows in one loop.
pub(super) fn powers(c: &mut Rec, site: &'static str, x: Fv, n: usize) -> Vec<Fv> {
    let mut o = vec![one(), x];
    if n > 2 {
        let mut last = x;
        let more: Vec<Fv> = c.each(site, n - 2, |c, _| {
            last = c.row(&[pr(last, x)]);
            last
        });
        o.extend(more);
    }
    o.truncate(n);
    o
}
/// The sum over (h, l) of hi[h] lo[l] v[h |lo| + l], in two levels of rows, so that lo and hi alone are
/// multipliers.
pub(super) fn dot2(c: &mut Rec, site: &'static str, lo: &[Fv], hi: &[Fv], v: &[Fv]) -> Fv {
    // One row for each l, with its cells over h.
    let inner: Vec<Fv> = c.each(site, lo.len(), |c, l| {
        c.row(&(0..hi.len()).map(|h| pr(hi[h], v[h * lo.len() + l])).collect::<Vec<_>>())
    });
    c.row(&(0..lo.len()).map(|l| pr(lo[l], inner[l])).collect::<Vec<_>>())
}
