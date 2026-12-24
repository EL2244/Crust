//! Products in E of three limbs, K[Y]/(Y^3 + Y + 1), on eight lanes. A product of two elements takes six
//! carry-less products of 64-bit words for each half of the lanes (Karatsuba), and a sum of products is
//! reduced once.

use super::*;
/// An unreduced sum of products: four carry-less accumulators for the even lanes and four for the odd ones,
/// from which reduce forms the three limbs.
#[derive(Copy, Clone)]
pub struct Acc(pub(crate) [V; 8]);
impl Default for Acc {
    fn default() -> Acc {
        Acc::new()
    }
}
impl Acc {
    /// An empty sum.
    #[inline(always)]
    pub fn new() -> Acc {
        Acc([zero(); 8])
    }
    /// Adds a b.
    #[inline(always)]
    pub fn add(&mut self, a: E8, b: E8) {
        let (a, b) = (a.0, b.0);
        let s = &mut self.0;
        let (x01, y01, x02, y02, x12, y12) = (
            xor(a[0], a[1]),
            xor(b[0], b[1]),
            xor(a[0], a[2]),
            xor(b[0], b[2]),
            xor(a[1], a[2]),
            xor(b[1], b[2]),
        );
        macro_rules! half {
            ($f:ident, $o:expr) => {
                let (p1, q12) = ($f(a[1], b[1]), $f(x12, y12));
                s[$o] = xor(s[$o], $f(a[0], b[0]));
                s[$o + 1] = xor(xor3(s[$o + 1], $f(a[2], b[2]), q12), p1);
                s[$o + 2] = xor3(s[$o + 2], $f(x01, y01), q12);
                s[$o + 3] = xor3(s[$o + 3], $f(x02, y02), p1);
            };
        }
        half!(cl0, 0);
        half!(cl1, 4);
    }
    /// Adds a b + c d.
    #[inline(always)]
    pub(crate) fn add2(&mut self, a: E8, b: E8, c: E8, d: E8) {
        self.add(a, b);
        self.add(c, d)
    }
    /// The sum, reduced.
    #[inline(always)]
    pub fn reduce(self) -> E8 {
        let s = self.0;
        E8([
            red(xor(s[0], s[1]), xor(s[4], s[5])),
            red(xor(s[0], s[2]), xor(s[4], s[6])),
            red(xor(s[0], s[3]), xor(s[4], s[7])),
        ])
    }
    /// The sum plus c, reduced.
    #[inline(always)]
    pub(crate) fn reduce_add(self, c: E8) -> E8 {
        self.reduce().add(c)
    }
}
/// Reduces eight products of degree at most 126 in X, e for the even lanes and o for the odd ones, modulo
/// X^64 + X^4 + X^3 + X + 1, with X^4 + X^3 + X + 1 = (X + 1)(X^3 + 1).
#[inline(always)]
fn red(e: V, o: V) -> V {
    let (lo, hi) = (_mm512_unpacklo_epi64(e, o), _mm512_unpackhi_epi64(e, o));
    let t = xor3(hi, _mm512_srli_epi64::<60>(hi), _mm512_srli_epi64::<61>(hi));
    let u = xor(t, _mm512_add_epi64(t, t));
    xor3(lo, u, _mm512_slli_epi64::<3>(u))
}
/// The product a b.
#[inline(always)]
pub fn mul(a: E8, b: E8) -> E8 {
    let (a, b) = (a.0, b.0);
    let (x01, y01, x02, y02, x12, y12) = (
        xor(a[0], a[1]),
        xor(b[0], b[1]),
        xor(a[0], a[2]),
        xor(b[0], b[2]),
        xor(a[1], a[2]),
        xor(b[1], b[2]),
    );
    macro_rules! half {
        ($f:ident) => {{
            let (p0, p1, q12) = ($f(a[0], b[0]), $f(a[1], b[1]), $f(x12, y12));
            let u = xor(p0, p1);
            [xor3(u, $f(a[2], b[2]), q12), xor3(p0, $f(x01, y01), q12), xor(u, $f(x02, y02))]
        }};
    }
    let (e, o) = (half!(cl0), half!(cl1));
    E8([red(e[0], o[0]), red(e[1], o[1]), red(e[2], o[2])])
}
/// A product whose reduction is still to come, so that a chain of products can reduce each one beside the
/// next. With three limbs a product is reduced at once, and end writes it out.
pub trait Pending: Copy {
    /// Writes the product into out.
    fn end(self, out: &mut E8);
}
impl Pending for () {
    #[inline(always)]
    fn end(self, _: &mut E8) {}
}
/// A product whose value replaces out.
#[derive(Copy, Clone)]
pub struct Wide(E8);
impl Pending for Wide {
    #[inline(always)]
    fn end(self, out: &mut E8) {
        *out = self.0
    }
}
/// A product by a constant, which is added to out.
#[derive(Copy, Clone)]
pub struct Dual(E8);
impl Pending for Dual {
    #[inline(always)]
    fn end(self, out: &mut E8) {
        *out = out.add(self.0)
    }
}
/// A constant factor, in every lane.
#[derive(Copy, Clone)]
pub struct By(E8);
impl By {
    /// c in every lane.
    #[inline(always)]
    pub fn new(c: E) -> By {
        By(E8::splat(c))
    }
}
/// Starts a b, and writes the pending product last into out.
#[inline(always)]
pub fn start(a: E8, b: E8, last: impl Pending, out: &mut E8) -> Wide {
    last.end(out);
    Wide(mul(a, b))
}
/// Starts a c for a constant c, and writes the pending product last into out.
#[inline(always)]
pub(crate) fn start_by(a: E8, c: &By, last: impl Pending, out: &mut E8) -> Dual {
    last.end(out);
    Dual(mul(a, c.0))
}
/// The square of x: (a + b Y + c Y^2)^2 = a^2 + c^2 Y + (b^2 + c^2) Y^2, as Y^4 = Y^2 + Y.
#[inline(always)]
pub fn sqr8(x: E8) -> E8 {
    let [a, b, c] = crate::boolean::arr::map(x.0, |a| {
        reduce8(_mm512_clmulepi64_epi128::<0x00>(a, a), _mm512_clmulepi64_epi128::<0x11>(a, a))
    });
    E8([a, c, xor(b, c)])
}
