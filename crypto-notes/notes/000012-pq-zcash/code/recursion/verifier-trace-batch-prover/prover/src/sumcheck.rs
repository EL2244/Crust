//! Round messages and folds on tables of F8.
use crate::{bases::*, f8::*, *};
pub fn plain(t: F, p: &[F], r: F) -> F { p[0] + r * (t + p[1] + r * p[1]) }
pub fn cubic(t: F, p: &[F], r: F) -> F { p[0] + r * (t + p[1] + p[2] + r * (p[1] + r * p[2])) }
/// Plain round that pairs whole vectors 2 i, 2 i + 1 within runs of g; a missing partner is zero.
pub fn msg_runs(u: &[F8], v: &[F8], g: usize) -> [F; 2] { let (mut a, mut b) = (Sum::zero(), Sum::zero());
    for (u, v) in u.chunks(g).zip(v.chunks(g)) { for (u, v) in u.chunks(2).zip(v.chunks(2)) { let w = u[0].wide(&v[0]); a.acc(&w);
        if u.len() == 2 { b.acc(&u[0].add(&u[1]).wide(&v[0].add(&v[1]))); } else { b.acc(&w); } } } [a.get(), b.get()] }
/// Folds in place and returns the new length.
pub fn fold_runs(u: &mut [F8], g: usize, r: F) -> usize { let (r, n, z) = (F8::splat(r), u.len(), F8::zero()); let mut o = 0;
    for s in (0..n).step_by(g) { let e = (s + g).min(n); for i in (s..e).step_by(2) { u[o] = u[i].fold(if i + 1 < e { &u[i + 1] } else { &z }, &r); o += 1; } } o }
/// Plain round on the lowest variable of flat tables; v is at least as long as u rounded up to even.
pub fn msg_low(u: &[F8], v: &[F8]) -> [F; 2] { let (mut a, mut b, z) = (Sum::zero(), Sum::zero(), F8::zero());
    for (u, v) in u.chunks(2).zip(v.chunks(2)) { let ((u0, u1), (v0, v1)) = (u[0].split(u.get(1).unwrap_or(&z)), v[0].split(&v[1])); a.acc(&u0.wide(&v0)); b.acc(&u0.add(&u1).wide(&v0.add(&v1))); }
    [a.get(), b.get()] }
pub fn fold_low(u: &mut [F8], r: F) -> usize { let (r, n, z) = (F8::splat(r), u.len(), F8::zero());
    for i in 0..n.div_ceil(2) { let (e, o) = u[2 * i].split(if 2 * i + 1 < n { &u[2 * i + 1] } else { &z }); u[i] = e.fold(&o, &r); } n.div_ceil(2) }
pub fn msg_scalar(u: &[F], v: &[F]) -> [F; 2] { let (mut a, mut b) = (F::ZERO, F::ZERO);
    for (u, v) in u.chunks(2).zip(v.chunks(2)) { a += u[0] * v[0]; b += (u[0] + u[1]) * (v[0] + v[1]); } [a, b] }
pub fn fold_scalar(u: &[F], r: F) -> Vec<F> { u.chunks(2).map(|p| p[0] + r * (p[0] + p[1])).collect() }
#[inline(always)] fn times_y(a: &F8) -> F8 { F8([a.0[2], x2(a.0[0], a.0[2]), a.0[1]]) }
/// Sums for a cubic round on w (a b + c): its values at 0 and Y, and its leading coefficient.
#[derive(Clone, Copy)] pub struct Cubic(pub [Sum; 3]);
impl Cubic {
    pub fn new() -> Cubic { Cubic([Sum::zero(); 3]) }
    #[inline(always)] pub fn acc(&mut self, a: [&F8; 2], b: [&F8; 2], c: [&F8; 2], w: [&F8; 2]) {
        let (q0, q1, q2, dw) = (a[0].mul(b[0]).add(c[0]), a[1].mul(b[1]).add(c[1]), a[0].add(a[1]).mul(&b[0].add(b[1])), w[0].add(w[1]));
        let qy = q0.add(&times_y(&q0.add(&q1).add(&q2).add(&times_y(&q2))));
        self.0[0].acc(&q0.wide(w[0])); self.0[1].acc(&qy.wide(&w[0].add(&times_y(&dw)))); self.0[2].acc(&q2.wide(&dw)); }
    /// (p0, p2, p3), given the claim t = p1 + p2 + p3
    pub fn msg(&self, t: F) -> [F; 3] { let [p0, py, p3] = self.0.map(|s| s.get()); [p0, (py + p0 + F::Y * (t + p3) + F::Y * F::Y2 * p3) * (F::Y + F::Y2).inv(), p3] }
}
pub fn cubic_scalar(t: &[Vec<F>; 4]) -> [F; 3] { let mut p = [F::ZERO; 3];
    for i in (0..t[0].len()).step_by(2) { let d = |k: usize| t[k][i] + t[k][i + 1]; let (q0, q2) = (t[0][i] * t[1][i] + t[2][i], d(0) * d(1)); let q1 = t[0][i + 1] * t[1][i + 1] + t[2][i + 1] + q0 + q2;
        p[0] += t[3][i] * q0; p[1] += t[3][i] * q2 + d(3) * q1; p[2] += d(3) * q2; } p }
/// ten(z) as a table over the low variables and one over the others
pub fn ten(z: F, m: usize, lo: usize) -> (Vec<F8>, Vec<F>) { let s = subspace(z, m);
    let t = |s: &[F]| s.iter().fold(vec![F::ONE], |t, x| { let u: Vec<F> = t.iter().map(|e| *e * *x).collect(); [t, u].concat() }); (pack(&t(&s[..lo])), t(&s[lo..])) }
