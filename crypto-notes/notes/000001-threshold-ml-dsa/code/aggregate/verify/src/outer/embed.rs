//! The maps between E2 and E4, and sums over E2 (outer proof, section 1).

use crate::E;
use crate::field::kmul;
use crate::field::kmul_x;
use crate::subfield::Fe;
use crate::subfield::S2;
use crate::subfield::Wide2;
use alloc::vec::Vec;

/// The image of the generator of E2.
const U: E<4> = E([0x8e599c5a232d87bc, 0x2adec2f6fb57d3df, 0xaab608238858a420, 0xc034656ab987bbf2]);
/// Each e is p0(e) + p1(e) Y with parts in E2. P0 and P1 hold the parts of Y^2 and Y^3.
const P0: [S2; 2] =
    [S2([0xc5c2c5b07b6f896c, 0xc034656ab987bbf2]), S2([0x39f6a163d13b42e7, 0x4034656ab987bbfe])];
const P1: [S2; 2] =
    [S2([0x18ef95c0b8a653e4, 0x800000000000000d]), S2([0x5d459aa5b0c6ad77, 0x4034656ab987bbff])];

/// The embedding "emb".
pub(crate) fn iota(z: S2) -> E<4> {
    E::from_k(z.0[0]) + U.mul_k(z.0[1])
}

/// p0(e) and p1(e).
pub(crate) fn parts(e: E<4>) -> [S2; 2] {
    [S2([e.0[0], 0]) + dot_k(&P0, &e.0[2..]), S2([e.0[1], 0]) + dot_k(&P1, &e.0[2..])]
}

/// The map lam_rho, by its values at 1, Y, Y^2 and Y^3.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Lam(pub(crate) [S2; 4]);
impl Lam {
    pub(crate) fn new(rho: S2) -> Self {
        let mut v = [S2::ZERO; 4];
        for l in 0..4 {
            let [p0, p1] = parts(E::basis(l));
            v[l] = p0 + rho * p1
        }
        Self(v)
    }
    pub(crate) fn of(&self, e: E<4>) -> S2 {
        dot_k(&self.0, &e.0)
    }
}

/// v^(2^n).
fn squared(mut v: u64, n: usize) -> u64 {
    for _ in 0..n {
        v = kmul(v, v)
    }
    v
}

/// The inverse, through the norm. Zero maps to zero.
pub(crate) fn inverse(z: S2) -> S2 {
    let conjugate = S2([z.0[0] ^ kmul_x(z.0[1]), z.0[1]]);
    let norm = (z * conjugate).0[0];
    let (mut r, mut n) = (norm, 1);
    while n < 63 {
        r = kmul(squared(kmul(squared(r, n), r), 1), norm);
        n = 2 * n + 1
    }
    conjugate.mul_k(kmul(r, r))
}

/// The inner product over the shorter list.
pub(crate) fn dot(a: &[S2], b: &[S2]) -> S2 {
    let mut s = Wide2::zero();
    for i in 0..a.len().min(b.len()) {
        s.add_mul(a[i], b[i])
    }
    s.reduce()
}
/// The same, with words of K.
pub(crate) fn dot_k(a: &[S2], k: &[u64]) -> S2 {
    let mut s = Wide2::zero();
    for i in 0..a.len().min(k.len()) {
        s.add_mul_k(a[i], k[i])
    }
    s.reduce()
}
/// eq(r, i) for each i.
pub(crate) fn eq_table(r: &[S2]) -> Vec<S2> {
    let mut t = Vec::with_capacity(1 << r.len());
    t.push(S2::ONE);
    for &x in r {
        for i in 0..t.len() {
            let high = t[i] * x;
            t[i] += high;
            t.push(high)
        }
    }
    t
}
/// eq(a, b) over the shorter list.
pub(crate) fn eq(a: &[S2], b: &[S2]) -> S2 {
    let mut s = S2::ONE;
    for i in 0..a.len().min(b.len()) {
        s = s * (S2::ONE + a[i] + b[i])
    }
    s
}
