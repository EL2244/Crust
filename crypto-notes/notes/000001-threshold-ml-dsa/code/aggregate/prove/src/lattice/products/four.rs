//! Products in E of four limbs, K[Y]/(Y^4 + Y^3 + (X + 1) Y + 1), on eight lanes, by two levels of Karatsuba:
//! nine carry-less products of 64-bit words for each half of the lanes. A chain of products reduces each
//! product between the multiplications of the next (Pending), since the two kinds of work use different ports
//! and the processor does not look far enough ahead to mix them.

use super::*;
/// The nine operands of two-level Karatsuba.
#[inline(always)]
fn ops(a: E8) -> [V; 9] {
    let a = a.0;
    let (s, t) = (xor(a[0], a[2]), xor(a[1], a[3]));
    [a[0], a[1], xor(a[0], a[1]), a[2], a[3], xor(a[2], a[3]), s, t, xor(s, t)]
}
/// With c_i the coefficient of Y^i of a product: limb 0 is o_0 and limb l > 0 is o_l + X o_(3 + l), where o =
/// (c0 + c4 + c5 + c6, c1 + c4, c2 + c5, c3 + c4 + c5, c4 + c5 + c6, c5 + c6, c6).
#[inline(always)]
fn coeffs(p: &[V]) -> [V; 7] {
    let (a, b) = (xor3(p[1], p[4], p[5]), xor3(p[0], p[2], p[3]));
    [
        xor3(a, p[0], p[7]),
        xor3(b, p[4], p[7]),
        xor3(a, p[0], p[6]),
        xor(b, xor3(p[4], p[6], p[8])),
        xor(a, p[7]),
        xor(p[3], p[5]),
        p[4],
    ]
}
/// For each value x from from to from + 7 of the four top bits of a high word: the byte that those bits add
/// to the low word once X^64 = X^4 + X^3 + X + 1 is applied twice.
const fn spill(from: u64) -> u64 {
    let (mut v, mut r) = (0, 0u64);
    while v < 8 {
        let x = from + v;
        let s = x ^ (x >> 1) ^ (x >> 3);
        r |= (s ^ (s << 1) ^ (s << 3) ^ (s << 4)) << (8 * v);
        v += 1;
    }
    r
}
/// One limb of the reduction of p + X q, plus more, for the even and the odd lanes. p and q hold 128-bit
/// values of degree at most 126.
#[inline(always)]
fn limb(p: [V; 2], q: Option<[V; 2]>, mut more: Option<V>) -> V {
    let tab = _mm512_broadcast_i32x4(_mm_set_epi64x(const { spill(8) } as i64, const { spill(0) } as i64));
    let (lo, mut hi) = (_mm512_unpacklo_epi64(p[0], p[1]), _mm512_unpackhi_epi64(p[0], p[1]));
    if let Some(q) = q {
        let (a, b) = (_mm512_unpacklo_epi64(q[0], q[1]), _mm512_unpackhi_epi64(q[0], q[1]));
        let twice = _mm512_add_epi64(a, a);
        more = Some(more.map_or(twice, |c| xor(c, twice)));
        hi = xor(hi, _mm512_shldi_epi64::<1>(b, a));
    }
    let u = xor(hi, _mm512_add_epi64(hi, hi));
    let (x, y) =
        (xor3(lo, _mm512_shuffle_epi8(tab, _mm512_srli_epi64::<60>(hi)), u), _mm512_slli_epi64::<3>(u));
    more.map_or(xor(x, y), |c| xor3(x, y, c))
}
/// The reduction of coeffs' values for the even lanes (e) and the odd ones (o), plus c.
#[inline(always)]
fn finish(e: [V; 7], o: [V; 7], c: Option<E8>) -> E8 {
    E8(crate::boolean::arr::from_fn(|l| {
        limb([e[l], o[l]], (l > 0).then_some([e[(3 + l) % 7], o[(3 + l) % 7]]), c.map(|c| c.0[l]))
    }))
}
/// A product whose reduction is still to come. A chain of products reduces each one between the
/// multiplications of the next.
pub trait Pending: Copy {
    /// Step L of four of the reduction into out.
    fn step<const L: usize>(self, out: &mut E8);
    /// All four steps.
    #[inline(always)]
    fn end(self, out: &mut E8) {
        self.step::<0>(out);
        self.step::<1>(out);
        self.step::<2>(out);
        self.step::<3>(out)
    }
}
impl Pending for () {
    #[inline(always)]
    fn step<const L: usize>(self, _: &mut E8) {}
}
/// The values of coeffs for the even and the odd lanes. Their reduction replaces out.
#[derive(Copy, Clone)]
pub struct Wide([[V; 2]; 7]);
impl Pending for Wide {
    #[inline(always)]
    fn step<const L: usize>(self, out: &mut E8) {
        out.0[L] = limb(self.0[L], (L > 0).then_some(self.0[(3 + L) % 7]), None)
    }
}
/// The carry-less products of the low words and of the high words of a and b.
#[inline(always)]
fn cl(a: V, b: V) -> [V; 2] {
    [cl0(a, b), cl1(a, b)]
}
/// The lane-wise sum of two pairs of vectors.
#[inline(always)]
fn x2(a: [V; 2], b: [V; 2]) -> [V; 2] {
    [xor(a[0], b[0]), xor(a[1], b[1])]
}
/// The lane-wise sum of three pairs of vectors.
#[inline(always)]
fn x3(a: [V; 2], b: [V; 2], c: [V; 2]) -> [V; 2] {
    [xor3(a[0], b[0], c[0]), xor3(a[1], b[1], c[1])]
}
/// Starts a b, and reduces the pending product last into out between its multiplications.
#[inline(always)]
pub fn start(a: E8, b: E8, last: impl Pending, out: &mut E8) -> Wide {
    let (a, b) = (a.0, b.0);
    let p4 = cl(a[3], b[3]);
    last.step::<0>(out);
    let (p5, p1) = (cl(xor(a[2], a[3]), xor(b[2], b[3])), cl(a[1], b[1]));
    last.step::<1>(out);
    let (x, p3) = (x3(p1, p4, p5), cl(a[2], b[2]));
    let (o5, p0) = (x2(p3, p5), cl(a[0], b[0]));
    last.step::<2>(out);
    let y = x2(x3(p0, cl(xor(a[0], a[1]), xor(b[0], b[1])), p3), p4);
    let (t, u) = (xor(a[1], a[3]), xor(b[1], b[3]));
    let p7 = cl(t, u);
    last.step::<3>(out);
    let o4 = x2(x, p7);
    let (o0, o1) = (x2(o4, p0), x2(y, p7));
    let (s, v) = (xor(a[0], a[2]), xor(b[0], b[2]));
    let p6 = cl(s, v);
    Wide([o0, o1, x3(x, p0, p6), x3(y, p6, cl(xor(s, t), xor(v, u))), o4, o5, p4])
}
/// A constant factor c. With h(z) the last limb of z, the values d_i = h(a c Y^i) are sums of the nine
/// products of ops(a) with these words, and they give a c = (d2 + d3 + (X + 1) d0, d1 + d2, d0 + d1, d0). So
/// four values are reduced, where a product of two variables has seven.
#[derive(Copy, Clone)]
pub struct By([V; 9]);
impl By {
    /// The words for c.
    #[inline(always)]
    pub fn new(c: E) -> By {
        let twice = |a: u64| (a << 1) ^ ((a >> 63) * 0x1b);
        let [c0, c1, c2, c3] = c.0;
        // h_i = h(c Y^i), and h_(i + 4) = h_(i + 3) + (X + 1) h_(i + 1) + h_i.
        let (h0, h1, h2) = (c3, c2 ^ c3, c1 ^ c2 ^ c3);
        let h3 = c0 ^ c1 ^ c2 ^ twice(c3);
        let h4 = h3 ^ twice(h1) ^ h1 ^ h0;
        let h5 = h4 ^ twice(h2) ^ h2 ^ h1;
        let h6 = h5 ^ twice(h3) ^ h3 ^ h2;
        let w = [
            h0 ^ h1 ^ h2 ^ h3,
            h1 ^ h2 ^ h3 ^ h4,
            h1 ^ h3,
            h2 ^ h3 ^ h4 ^ h5,
            h3 ^ h4 ^ h5 ^ h6,
            h3 ^ h5,
            h2 ^ h3,
            h3 ^ h4,
            h3,
        ];
        By(crate::boolean::arr::map(w, splat))
    }
}
/// d0, d0 + d1, d1 + d2 and d2 + d3 of By, for the even and the odd lanes. Their reduction is added to out.
#[derive(Copy, Clone)]
pub struct Dual([[V; 2]; 4]);
impl Pending for Dual {
    #[inline(always)]
    fn step<const L: usize>(self, out: &mut E8) {
        if L == 0 {
            let d0 = limb(self.0[0], None, None);
            (out.0[0], out.0[3]) = (xor3(out.0[0], d0, mulx8(d0)), xor(out.0[3], d0))
        } else {
            out.0[3 - L] = limb(self.0[L], None, Some(out.0[3 - L]))
        }
    }
}
/// Starts a c for a constant c, and reduces the pending product last into out between its multiplications.
#[inline(always)]
pub(crate) fn start_by(a: E8, c: &By, last: impl Pending, out: &mut E8) -> Dual {
    let (a, c) = (a.0, &c.0);
    let (s, t) = (xor(a[0], a[2]), xor(a[1], a[3]));
    let (m6, m7) = (cl(s, c[6]), cl(t, c[7]));
    last.step::<0>(out);
    let (u, d) = (x2(m6, m7), x2(m6, cl(xor(s, t), c[8])));
    let m0 = cl(a[0], c[0]);
    last.step::<1>(out);
    let m2 = cl(xor(a[0], a[1]), c[2]);
    let (d0, m1) = (x3(d, m0, m2), cl(a[1], c[1]));
    last.step::<2>(out);
    let (d1, d2, m3) = (x3(u, m0, m1), x3(u, m1, m2), cl(a[2], c[3]));
    let d2 = x3(d2, m3, cl(xor(a[2], a[3]), c[5]));
    last.step::<3>(out);
    Dual([d0, d1, d2, x3(u, m3, cl(a[3], c[4]))])
}
/// An unreduced sum of products: the nine Karatsuba products of each pair, for the even lanes and for the odd
/// ones.
#[derive(Copy, Clone)]
pub struct Acc([V; 18]);
impl Default for Acc {
    fn default() -> Acc {
        Acc::new()
    }
}
impl Acc {
    /// An empty sum.
    #[inline(always)]
    pub fn new() -> Acc {
        Acc([zero(); 18])
    }
    /// Adds a b.
    #[inline(always)]
    pub fn add(&mut self, a: E8, b: E8) {
        let (a, b) = (ops(a), ops(b));
        for i in 0..9 {
            self.0[i] = xor(self.0[i], cl0(a[i], b[i]));
            self.0[9 + i] = xor(self.0[9 + i], cl1(a[i], b[i]));
        }
    }
    /// Adds a b, as add does.
    #[inline(always)]
    pub fn add_prod(&mut self, a: E8, b: E8) {
        self.add(a, b)
    }
    /// Adds a b + c d.
    #[inline(always)]
    pub(crate) fn add2(&mut self, a: E8, b: E8, c: E8, d: E8) {
        let (a, b, c, d) = (ops(a), ops(b), ops(c), ops(d));
        for i in 0..9 {
            self.0[i] = xor3(self.0[i], cl0(a[i], b[i]), cl0(c[i], d[i]));
            self.0[9 + i] = xor3(self.0[9 + i], cl1(a[i], b[i]), cl1(c[i], d[i]));
        }
    }
    /// The sum, reduced.
    #[inline(always)]
    pub fn reduce(self) -> E8 {
        finish(coeffs(&self.0[..9]), coeffs(&self.0[9..]), None)
    }
    /// The sum plus c, reduced.
    #[inline(always)]
    pub(crate) fn reduce_add(self, c: E8) -> E8 {
        finish(coeffs(&self.0[..9]), coeffs(&self.0[9..]), Some(c))
    }
}
/// Adds a b + c d to acc.
#[inline(always)]
pub(crate) fn prod2(acc: &mut Acc, a: E8, b: E8, c: E8, d: E8) {
    acc.add2(a, b, c, d)
}
/// The product a b.
#[inline(always)]
pub fn mul(a: E8, b: E8) -> E8 {
    let mut s = Acc::new();
    s.add(a, b);
    s.reduce()
}
/// The square of x.
#[inline(always)]
pub fn sqr8(x: E8) -> E8 {
    let f = |c: fn(V, V) -> V| {
        let [a, b, d, e] = crate::boolean::arr::map(x.0, |v| c(v, v));
        let t = xor(d, e);
        [xor(a, t), d, b, d, t, e, e]
    };
    finish(f(cl0), f(cl1), None)
}
