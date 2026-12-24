//! K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1) on u64, and F = K[y]/(y^3 + y + 1), of 2^192 elements.
use crate::simd::*;
use std::ops::{Add, AddAssign, Mul, MulAssign};
use std::sync::OnceLock;

/// Reduces two products at once, given their low and high words. A product has degree at most 126.
#[inline(always)]
fn red2(lo: X, hi: X) -> X {
    let h = hi.xor3(hi.shr64::<61>(), hi.shr64::<60>());
    lo.xor3(h, h.shl64::<1>().xor3(h.shl64::<3>(), h.shl64::<4>()))
}
#[inline(always)]
pub fn kred(p: X) -> u64 {
    red2(p, p.unpackhi64(p)).lo()
}
#[inline(always)]
pub fn kwide(a: u64, b: u64) -> X {
    X::word(a).clmul::<0>(X::word(b))
}
#[inline(always)]
pub fn kmul(a: u64, b: u64) -> u64 {
    kred(kwide(a, b))
}
/// a^(2^n)
pub fn kfrob(a: u64, n: usize) -> u64 {
    (0..n).fold(a, |s, _| kmul(s, s))
}
/// The inverse in K, with 0 sent to 0, as the square of a^(2^63 - 1).
pub fn kinv(a: u64) -> u64 {
    let (mut r, mut n) = (a, 1);
    while n < 63 {
        r = kmul(kfrob(r, n), r);
        r = kmul(kmul(r, r), a);
        n = 2 * n + 1;
    }
    kmul(r, r)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default, Hash)]
#[repr(C)]
pub struct F(pub [u64; 3]);
/// An unreduced sum of products.
#[derive(Clone, Copy)]
pub struct Wide(pub X, pub X, pub X);
impl Wide {
    #[inline(always)]
    pub fn zero() -> Self {
        Wide(X::zero(), X::zero(), X::zero())
    }
    #[inline(always)]
    pub fn acc(&mut self, o: Wide) {
        *self = Wide(self.0.xor(o.0), self.1.xor(o.1), self.2.xor(o.2));
    }
    #[inline(always)]
    pub fn red(self) -> F {
        let [a, b] = red2(self.0.unpacklo64(self.1), self.0.unpackhi64(self.1)).words();
        F([a, b, kred(self.2)])
    }
}
impl F {
    pub const ZERO: F = F([0, 0, 0]);
    pub const ONE: F = F([1, 0, 0]);
    pub const Y: F = F([0, 1, 0]);
    pub const Y2: F = F([0, 0, 1]);
    #[inline(always)]
    pub fn k(a: u64) -> F {
        F([a, 0, 0])
    }
    /// The element in words 0 to 2 of w.
    #[inline(always)]
    pub fn at(w: &[u64]) -> F {
        F([w[0], w[1], w[2]])
    }
    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        self.0 == [0, 0, 0]
    }
    /// The product, before reduction in K. Seven carry-less products.
    #[inline(always)]
    pub fn wide(&self, o: &F) -> Wide {
        let (a, b, a2, b2) = (X::load(&self.0), X::load(&o.0), X::splat(self.0[2]), X::splat(o.0[2]));
        let (p0, p1, p2) = (a.clmul::<0>(b), a.clmul::<0x11>(b), a2.clmul::<0>(b2));
        let c1 = a.clmul::<0x01>(b).xor(a.clmul::<0x10>(b));
        let (ax, bx) = (a.xor(a2), b.xor(b2));
        let (q02, q12) = (ax.clmul::<0>(bx), ax.clmul::<0x11>(bx));
        // c2 = q02 + p0 + p2 + p1, c3 = q12 + p1 + p2, c4 = p2; then d0 = c0 + c3, d1 = c1 + c3 + c4, d2 = c2 + c4
        let s = q12.xor(p1);
        Wide(p0.xor3(s, p2), c1.xor(s), q02.xor3(p0, p1))
    }
    #[inline(always)]
    pub fn widek(&self, k: u64) -> Wide {
        let (a, k) = (X::load(&self.0), X::word(k));
        Wide(a.clmul::<0>(k), a.clmul::<1>(k), X::word(self.0[2]).clmul::<0>(k))
    }
    #[inline(always)]
    pub fn mulk(&self, k: u64) -> F {
        self.widek(k).red()
    }
    /// The product with y.
    #[inline(always)]
    pub fn muly(&self) -> F {
        let [a, b, c] = self.0;
        F([c, a ^ c, b])
    }
    #[inline(always)]
    pub fn sq(&self) -> F {
        let (a, a2) = (X::load(&self.0), X::word(self.0[2]));
        let p2 = a2.clmul::<0>(a2);
        Wide(a.clmul::<0>(a), p2, a.clmul::<0x11>(a).xor(p2)).red()
    }
    /// self^(2^n)
    pub fn frob(&self, n: usize) -> F {
        (0..n).fold(*self, |r, _| r.sq())
    }
    /// The inverse, with 0 sent to 0, through the norm to K; y^(2^64) = y^2.
    pub fn inv(&self) -> F {
        let conj = |a: F| F([a.0[0], a.0[2], a.0[1] ^ a.0[2]]);
        let a1 = conj(*self);
        let t = a1 * conj(a1);
        t.mulk(kinv((*self * t).0[0]))
    }
}
impl Add for F {
    type Output = F;
    #[inline(always)]
    fn add(self, o: F) -> F {
        F([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1], self.0[2] ^ o.0[2]])
    }
}
impl AddAssign for F {
    #[inline(always)]
    fn add_assign(&mut self, o: F) {
        *self = *self + o;
    }
}
impl Mul for F {
    type Output = F;
    #[inline(always)]
    fn mul(self, o: F) -> F {
        self.wide(&o).red()
    }
}
impl MulAssign for F {
    #[inline(always)]
    fn mul_assign(&mut self, o: F) {
        *self = *self * o;
    }
}
pub fn dot(a: &[F], b: &[F]) -> F {
    let mut s = Wide::zero();
    for (x, y) in a.iter().zip(b) {
        s.acc(x.wide(y));
    }
    s.red()
}
/// The words of a list of elements.
pub fn words_of(v: &[F]) -> &[u64] {
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u64, 3 * v.len()) }
}
/// The elements in a list of words.
pub fn elems(w: &[u64]) -> Vec<F> {
    w.chunks_exact(3).map(F::at).collect()
}
/// The sum of lists of elements, entry by entry.
pub fn sum_lists<const N: usize>(v: Vec<[F; N]>) -> [F; N] {
    v.iter().fold([F::ZERO; N], |s, x| std::array::from_fn(|i| s[i] + x[i]))
}
/// 1, x, .., x^n
pub fn powers(x: F, n: usize) -> Vec<F> {
    let mut v = vec![F::ONE];
    for i in 0..n {
        v.push(v[i] * x);
    }
    v
}
/// The inverses of all entries, with 0 sent to 0.
pub fn batch_inv(v: &[F]) -> Vec<F> {
    if v.iter().any(|x| x.is_zero()) {
        return v.iter().map(|x| x.inv()).collect();
    }
    let (mut p, mut a) = (Vec::with_capacity(v.len()), F::ONE);
    for x in v {
        p.push(a);
        a *= *x;
    }
    a = a.inv();
    for i in (0..v.len()).rev() {
        p[i] *= a;
        a *= v[i];
    }
    p
}

/// Eight elements of F, word by word.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct F8(pub [V; 3]);
/// Eight unreduced sums: three words for the even lanes, then three for the odd ones.
#[derive(Clone, Copy)]
pub struct W8(pub [V; 6]);
/// Reduces eight products, given those of the even lanes and of the odd lanes.
#[inline(always)]
pub fn kred8(even: V, odd: V) -> V {
    kred8_parts(even.unpacklo64(odd), even.unpackhi64(odd))
}
/// Reduces eight products, given their low and high words.
#[inline(always)]
pub fn kred8_parts(lo: V, hi: V) -> V {
    let u = hi.xor3(hi.shr64::<60>(), hi.shr64::<61>());
    let v = u.xor(u.shl64::<1>());
    lo.xor3(v, v.shl64::<3>())
}
/// Lane by lane product in K.
#[inline(always)]
pub fn kmul8(a: V, b: V) -> V {
    kred8(a.clmul::<0>(b), a.clmul::<0x11>(b))
}
impl F8 {
    #[inline(always)]
    pub fn zero() -> F8 {
        F8([V::zero(); 3])
    }
    #[inline(always)]
    pub fn all(a: &F) -> F8 {
        F8(a.0.map(V::splat64))
    }
    #[inline(always)]
    pub fn from_fn(f: impl Fn(usize) -> F) -> F8 {
        let mut o = [[0u64; 8]; 3];
        for i in 0..8 {
            let e = f(i);
            for l in 0..3 {
                o[l][i] = e.0[l];
            }
        }
        F8(o.map(V::from_words))
    }
    /// The first eight elements of v.
    #[inline(always)]
    pub fn load(v: &[F]) -> F8 {
        assert!(v.len() >= 8);
        F8(unsafe { V::load3(v.as_ptr() as _) })
    }
    #[inline(always)]
    pub fn store(self, v: &mut [F]) {
        assert!(v.len() >= 8);
        unsafe { V::store3(self.0, v.as_mut_ptr() as _) }
    }
    /// The first eight elements of v, with zeros past its end.
    #[inline(always)]
    pub fn load_n(v: &[F]) -> F8 {
        if v.len() >= 8 {
            F8::load(v)
        } else {
            F8::from_fn(|i| v.get(i).copied().unwrap_or(F::ZERO))
        }
    }
    /// Groups of eight, the last one filled with zeros.
    pub fn pack(v: &[F]) -> Vec<F8> {
        v.chunks(8).map(F8::load_n).collect()
    }
    pub fn unpack(v: &[F8], n: usize) -> Vec<F> {
        v.iter().flat_map(|x| x.un()).take(n).collect()
    }
    #[inline(always)]
    pub fn un(self) -> [F; 8] {
        let mut o = [F::ZERO; 8];
        self.store(&mut o);
        o
    }
    #[inline(always)]
    pub fn sq(self) -> F8 {
        let [p, q, r] = self.0;
        let (a, b) = (r.clmul::<0>(r), r.clmul::<0x11>(r));
        W8([p.clmul::<0>(p), a, a.xor(q.clmul::<0>(q)), p.clmul::<0x11>(p), b, b.xor(q.clmul::<0x11>(q))]).red()
    }
    #[inline(always)]
    pub fn muly(self) -> F8 {
        F8([self.0[2], self.0[0].xor(self.0[2]), self.0[1]])
    }
    #[inline(always)]
    pub fn add(self, o: F8) -> F8 {
        F8([self.0[0].xor(o.0[0]), self.0[1].xor(o.0[1]), self.0[2].xor(o.0[2])])
    }
    #[inline(always)]
    pub fn mask(self, m: u8) -> F8 {
        F8(self.0.map(|x| x.mask64(m)))
    }
    /// Lanes N.. of l, then the first lanes of h.
    #[inline(always)]
    pub fn align<const N: i32>(h: &F8, l: &F8) -> F8 {
        F8([V::align64::<N>(h.0[0], l.0[0]), V::align64::<N>(h.0[1], l.0[1]), V::align64::<N>(h.0[2], l.0[2])])
    }
    #[inline(always)]
    pub fn mul(self, o: F8) -> F8 {
        let mut w = W8::zero();
        w.fma(self, o);
        w.red()
    }
    #[inline(always)]
    pub fn mulk(self, k: V) -> F8 {
        F8(self.0.map(|x| kmul8(x, k)))
    }
    /// self + r (self + o): the fold of a pair at r
    #[inline(always)]
    pub fn fold(self, o: F8, r: F8) -> F8 {
        self.add(self.add(o).mul(r))
    }
}
impl W8 {
    #[inline(always)]
    pub fn zero() -> W8 {
        W8([V::zero(); 6])
    }
    /// Adds a b, by six products a lane (Karatsuba).
    #[inline(always)]
    pub fn fma(&mut self, a: F8, b: F8) {
        let ([p, q, r], [x, y, z]) = (a.0, b.0);
        let (pq, pr, qr, xy, xz, yz) = (p.xor(q), p.xor(r), q.xor(r), x.xor(y), x.xor(z), y.xor(z));
        let s = &mut self.0;
        macro_rules! half {
            ($m:expr, $o:expr) => {
                let (p0, p1) = (p.clmul::<$m>(x), q.clmul::<$m>(y));
                let u = p0.xor(qr.clmul::<$m>(yz));
                s[$o] = s[$o].xor3(u, p1.xor(r.clmul::<$m>(z)));
                s[$o + 1] = s[$o + 1].xor3(u, pq.clmul::<$m>(xy));
                s[$o + 2] = s[$o + 2].xor3(p0.xor(p1), pr.clmul::<$m>(xz));
            };
        }
        half!(0, 0);
        half!(0x11, 3);
    }
    /// Adds a k, for k in K.
    #[inline(always)]
    pub fn fmak(&mut self, a: F8, k: V) {
        for l in 0..3 {
            self.0[l] = self.0[l].xor(a.0[l].clmul::<0>(k));
            self.0[3 + l] = self.0[3 + l].xor(a.0[l].clmul::<0x11>(k));
        }
    }
    /// Adds a k into half of the words, which serves sum but not red.
    #[inline(always)]
    pub fn fmak_sum(&mut self, a: F8, k: V) {
        for l in 0..3 {
            self.0[l] = self.0[l].xor3(a.0[l].clmul::<0>(k), a.0[l].clmul::<0x11>(k));
        }
    }
    #[inline(always)]
    pub fn red(self) -> F8 {
        let s = self.0;
        F8([kred8(s[0], s[3]), kred8(s[1], s[4]), kred8(s[2], s[5])])
    }
    /// The sum of the lanes, unreduced.
    #[inline(always)]
    pub fn wide(self) -> Wide {
        let s = self.0;
        Wide(s[0].xor(s[3]).fold128(), s[1].xor(s[4]).fold128(), s[2].xor(s[5]).fold128())
    }
    #[inline(always)]
    pub fn sum(self) -> F {
        self.wide().red()
    }
}
/// An element spread as (a0, a1 | a2, a0 + a1 | a0 + a2, a1 + a2), so that two vector products give the six products of Karatsuba.
#[derive(Clone, Copy)]
pub struct Spread(V);
/// A sum of products of spread elements.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct SpreadSum(V, V);
impl Spread {
    #[inline(always)]
    pub fn new(a: &F) -> Spread {
        let [a, b, c] = a.0;
        Spread(V::from_words([a, b, c, a ^ b, a ^ c, b ^ c, 0, 0]))
    }
    pub fn all(v: &[F]) -> Vec<Spread> {
        v.iter().map(Spread::new).collect()
    }
}
impl SpreadSum {
    #[inline(always)]
    pub fn zero() -> SpreadSum {
        SpreadSum(V::zero(), V::zero())
    }
    #[inline(always)]
    pub fn fma(&mut self, a: Spread, b: Spread) {
        if AVX512 {
            return *self = SpreadSum(self.0.xor(a.0.clmul::<0>(b.0)), self.1.xor(a.0.clmul::<0x11>(b.0)));
        }
        // the last quarter is empty
        let (a, b, mut s, mut t) = (a.0.quarters(), b.0.quarters(), self.0.quarters(), self.1.quarters());
        for i in 0..3 {
            (s[i], t[i]) = (s[i].xor(a[i].clmul::<0>(b[i])), t[i].xor(a[i].clmul::<0x11>(b[i])));
        }
        *self = unsafe { std::mem::transmute::<[[X; 4]; 2], SpreadSum>([s, t]) };
    }
    #[inline(always)]
    pub fn wide(self) -> Wide {
        let ([p0, p2, q02, _], [p1, q01, q12, _]) = (self.0.quarters(), self.1.quarters());
        let u = p0.xor(q12);
        Wide(u.xor3(p1, p2), u.xor(q01), p0.xor3(p1, q02))
    }
}
pub fn dot8(a: &[F8], b: &[F8]) -> F {
    let mut w = W8::zero();
    for (x, y) in a.iter().zip(b) {
        w.fma(*x, *y);
    }
    w.sum()
}

/// s eq(r, x) for all x, bit b of x against r[b].
pub fn eq_table(r: &[F], s: F) -> Vec<F> {
    let mut t = vec![F::ZERO; 1 << r.len()];
    t[0] = s;
    for (b, rb) in r.iter().enumerate() {
        let (lo, hi) = t.split_at_mut(1 << b);
        if b >= 3 {
            let rb = F8::all(rb);
            for (x, y) in lo.chunks_mut(8).zip(hi.chunks_mut(8)) {
                let u = F8::load(x);
                let p = u.mul(rb);
                p.store(y);
                u.add(p).store(x);
            }
            continue;
        }
        for (x, y) in lo.iter_mut().zip(hi) {
            *y = *x * *rb;
            *x += *y;
        }
    }
    t
}
/// The first n entries of s eq(r, .), with zeros past the table.
pub fn eq_prefix(r: &[F], mut s: F, n: usize) -> Vec<F> {
    let m = lg(n).min(r.len());
    for x in &r[m..] {
        s *= F::ONE + *x;
    }
    let mut t = eq_table(&r[..m], s);
    t.resize(n, F::ZERO);
    t
}
/// eq(r, .) in groups of eight; r has at least three entries.
pub fn eq_table8(r: &[F], s: F) -> Vec<F8> {
    let mut t = vec![F8::zero(); 1 << (r.len() - 3)];
    t[0] = F8::pack(&eq_table(&r[..3], s))[0];
    for (b, rb) in r[3..].iter().enumerate() {
        let (lo, hi) = t.split_at_mut(1 << b);
        let rb = F8::all(rb);
        for (x, y) in lo.iter_mut().zip(hi) {
            *y = x.mul(rb);
            *x = x.add(*y);
        }
    }
    t
}
/// eq(r, i) for one index
pub fn eq_at(r: &[F], i: usize) -> F {
    r.iter().enumerate().fold(F::ONE, |s, (b, x)| s * if i >> b & 1 == 1 { *x } else { F::ONE + *x })
}
/// eq(a, b), the shorter point extended by zeros
pub fn eq_points(a: &[F], b: &[F]) -> F {
    let at = |v: &[F], i: usize| v.get(i).copied().unwrap_or(F::ZERO);
    (0..a.len().max(b.len())).fold(F::ONE, |s, i| s * (F::ONE + at(a, i) + at(b, i)))
}
/// The least m with n <= 2^m.
pub const fn lg(n: usize) -> usize {
    n.next_power_of_two().trailing_zeros() as usize
}
/// The Cantor basis of K: b_0 = 1, b_i^2 + b_i = b_{i-1}, and bit 0 of b_i is clear.
pub fn cantor() -> &'static [u64; 64] {
    static C: OnceLock<[u64; 64]> = OnceLock::new();
    C.get_or_init(|| {
        // an echelon basis of the image of a -> a^2 + a, with preimages
        let mut piv: Vec<(u64, u64)> = vec![];
        let reduce = |piv: &[(u64, u64)], mut v: u64, mut p: u64| {
            for &(w, q) in piv {
                if v ^ w < v {
                    (v, p) = (v ^ w, p ^ q);
                }
            }
            (v, p)
        };
        for i in 0..64 {
            let (v, p) = reduce(&piv, kmul(1 << i, 1 << i) ^ (1 << i), 1 << i);
            if v != 0 {
                piv.push((v, p));
                piv.sort_by(|a, b| b.0.cmp(&a.0));
            }
        }
        let mut c = [1u64; 64];
        for i in 1..64 {
            c[i] = reduce(&piv, c[i - 1], 0).1 & !1;
            assert_eq!(kmul(c[i], c[i]) ^ c[i], c[i - 1]);
        }
        c
    })
}
/// The evaluation point with number x < 2^30. Also sigma_j(omega(x)) = omega(x >> j).
#[inline(always)]
pub fn omega(x: u64) -> u64 {
    static T: OnceLock<Vec<u64>> = OnceLock::new();
    let t = T.get_or_init(|| {
        let c = cantor();
        (0..3 * 1024).map(|i| (0..10).filter(|b| i >> b & 1 == 1).fold(0, |s, b| s ^ c[10 * (i >> 10) + b])).collect()
    });
    let x = x as usize;
    t[x & 1023] ^ t[1024 + (x >> 10 & 1023)] ^ t[2048 + (x >> 20 & 1023)]
}
/// sigma_j(z)
pub fn sigma(z: F, j: usize) -> F {
    (0..j).fold(z, |s, _| s.sq() + s)
}
/// (X_p(z)) for p < 2^m
pub fn basis_at(mut z: F, m: usize) -> Vec<F> {
    let mut t = vec![F::ONE; 1 << m];
    for b in 0..m {
        let (lo, hi) = t.split_at_mut(1 << b);
        for (x, y) in lo.iter().zip(hi) {
            *y = *x * z;
        }
        z = z.sq() + z;
    }
    t
}
/// The Lagrange basis on the first 2^m points, at a z outside them: sigma_m(z) / (z + omega(i)).
pub fn lagrange(z: F, m: usize) -> Vec<F> {
    let d: Vec<F> = (0..1 << m).map(|i| z + F::k(omega(i))).collect();
    let mut o = vec![F::ONE; 1 << m];
    for i in 1..1 << m {
        o[i] = o[i - 1] * d[i - 1];
    }
    let mut suffix = F::ONE;
    for i in (0..1 << m).rev() {
        o[i] *= suffix;
        suffix *= d[i];
    }
    o
}
/// moore()[j][i] = (x^i)^(2^-j)
pub fn moore() -> &'static Vec<[u64; 64]> {
    static C: OnceLock<Vec<[u64; 64]>> = OnceLock::new();
    C.get_or_init(|| {
        let mut m = vec![[0u64; 64]; 64];
        for i in 0..64 {
            let mut v = 1u64 << i;
            for s in 0..64 {
                m[(64 - s) % 64][i] = v;
                v = kmul(v, v);
            }
        }
        m
    })
}
/// Byte tables of the GF(2)-linear map that sends input bit i to img[i].
pub struct LinMap(pub Vec<[u64; 4]>);
impl LinMap {
    pub fn new(img: &[F]) -> Self {
        let mut t = vec![[0u64; 4]; img.len() / 8 * 256];
        for (t, img) in t.chunks_mut(256).zip(img.chunks(8)) {
            for v in 1..256usize {
                let (p, e) = (t[v & (v - 1)], img[v.trailing_zeros() as usize].0);
                t[v] = [p[0] ^ e[0], p[1] ^ e[1], p[2] ^ e[2], 0];
            }
        }
        LinMap(t)
    }
    /// The image of w, taken as input word g.
    #[inline(always)]
    pub fn word(&self, g: usize, w: u64) -> F {
        let r = xor_rows(self.0[g * 2048..g * 2048 + 2048].try_into().unwrap(), w);
        F([r[0], r[1], r[2]])
    }
    /// The image of an element, taken as three input words.
    #[inline(always)]
    pub fn elem(&self, e: &F) -> F {
        self.word(0, e.0[0]) + self.word(1, e.0[1]) + self.word(2, e.0[2])
    }
}
/// The rank over GF(2) of a list of elements.
pub fn rank_f2(v: &[F]) -> usize {
    let (mut piv, mut rank) = ([F::ZERO; 192], 0);
    for e in v {
        let mut x = *e;
        while let Some(l) = (0..3).rev().find(|&l| x.0[l] != 0) {
            let t = 64 * l + 63 - x.0[l].leading_zeros() as usize;
            if piv[t].is_zero() {
                piv[t] = x;
                rank += 1;
                break;
            }
            x += piv[t];
        }
        if rank == 192 {
            break;
        }
    }
    rank
}

#[cfg(test)]
mod tests {
    use super::*;
    fn slow(a: u64, b: u64) -> u64 {
        (0..64).rev().fold(0, |r: u64, i| (r << 1) ^ (0x1b * (r >> 63)) ^ (a * (b >> i & 1)))
    }
    #[test]
    fn arithmetic() {
        let (a, b) = (F([0x9e3779b97f4a7c15, 0xdeadbeefcafef00d, !3]), F([5, 0x8000000000000001, 0x243f6a8885a308d3]));
        assert_eq!(kmul(a.0[0], a.0[1]), slow(a.0[0], a.0[1]));
        assert_eq!(kmul(a.0[0], kinv(a.0[0])), 1);
        assert_eq!(a * a.inv(), F::ONE);
        assert_eq!(F::Y * F::Y2, F::Y + F::ONE);
        assert_eq!(a.sq(), a * a);
        assert_eq!(a.muly(), a * F::Y);
        assert_eq!(a.frob(192), a);
        assert_eq!(F8::all(&a).mul(F8::from_fn(|i| b.mulk(i as u64))).un()[5], a * b.mulk(5));
        assert_eq!(cantor()[23], 0xe916f3dfca4609d8);
        assert_eq!(sigma(F::k(omega(12345)), 4), F::k(omega(12345 >> 4)));
        let r = [a, b, a * b, a + b];
        assert_eq!(F8::unpack(&eq_table8(&r, a), 16), eq_table(&r, a));
        assert_eq!(lagrange(a, 6)[9] * (a + F::k(omega(9))), sigma(a, 6));
    }
}
