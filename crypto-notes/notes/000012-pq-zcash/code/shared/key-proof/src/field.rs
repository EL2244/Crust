//! K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1) as u64, and E = K[z]/(z^2 + z + x^61) = GF(2^128).
use std::arch::x86_64::*;
use std::ops::{Add, AddAssign, Mul, MulAssign};
use std::sync::OnceLock;

/// z^2 = z + W
pub const W: u64 = 1 << 61;
/// A Cantor basis of K: b_0 = 1 and b_(i+1)^2 + b_(i+1) = b_i.
pub const CANTOR: [u64; 33] = [
    0x1,
    0x19c9369f278adc02,
    0xa181e7d66f5ff794,
    0x5db84357ce785d08,
    0xb973d466f5c9d0ca,
    0x521ac889831a075e,
    0x33ce8beddc8a656,
    0xb5846c4e07b91010,
    0x4087b8cbb37a32ec,
    0xd0d3888c0ae17c,
    0xafd5ac70237f2222,
    0xe3f5af99cc3aaaf8,
    0x5a1db3b16a0b58b8,
    0x9947c54fe7ee248,
    0xe8eaf0e0068f544,
    0xa2a113500b4b4f5a,
    0xe96f9805d6ce0bb0,
    0x53496f8b5c9edd4c,
    0xad325cb6f4ac2a9e,
    0x4a8dcf8bd7ede826,
    0xa3e9c552b6434210,
    0x5fa92ad9c9bc7ed0,
    0xa389f910cd7734de,
    0xe916f3dfca4609d8,
    0xf89578714bd28f96,
    0x564dda59237a3352,
    0xad33bc6cc75aed38,
    0x57a3104fcd0e5f34,
    0xb0f502e4cd60039a,
    0xeb42e79f91f49f8c,
    0x54e5bf3774b3f850,
    0xb66864e6ec14b4d2,
    0xed57ce778f0d6244,
];
/// z / (1 + z)
pub const TAU6: E = E(1, 0x8e38e38e38e38e35);

#[inline(always)]
unsafe fn reduce(lo: __m128i, hi: __m128i) -> __m128i {
    // a product has degree at most 126, so bit 63 of hi is zero
    let h = _mm_xor_si128(hi, _mm_xor_si128(_mm_srli_epi64(hi, 61), _mm_srli_epi64(hi, 60)));
    let u = _mm_xor_si128(_mm_slli_epi64(h, 1), _mm_xor_si128(_mm_slli_epi64(h, 3), _mm_slli_epi64(h, 4)));
    _mm_xor_si128(lo, _mm_xor_si128(h, u))
}

#[inline(always)]
pub fn kmul(a: u64, b: u64) -> u64 {
    unsafe {
        let p = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64), 0);
        _mm_cvtsi128_si64(reduce(p, _mm_unpackhi_epi64(p, p))) as u64
    }
}

pub fn kinv(a: u64) -> u64 {
    let (mut r, mut s) = (1, a);
    for _ in 1..64 {
        s = kmul(s, s);
        r = kmul(r, s);
    }
    r
}

/// The element .0 + .1 z. Its bytes are the two words, little-endian.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C, align(16))]
pub struct E(pub u64, pub u64);

/// A sum of products before reduction: the coefficients of 1, z and z^2.
#[derive(Clone, Copy)]
pub struct Wide(__m128i, __m128i, __m128i);

impl Wide {
    #[inline(always)]
    pub fn zero() -> Wide {
        unsafe { Wide(_mm_setzero_si128(), _mm_setzero_si128(), _mm_setzero_si128()) }
    }
    /// self += a b
    #[inline(always)]
    pub fn mac(&mut self, a: E, b: E) {
        unsafe {
            let (a, b) = (a.v(), b.v());
            self.0 = _mm_xor_si128(self.0, _mm_clmulepi64_si128(a, b, 0x00));
            self.1 = _mm_xor_si128(self.1, _mm_xor_si128(_mm_clmulepi64_si128(a, b, 0x01), _mm_clmulepi64_si128(a, b, 0x10)));
            self.2 = _mm_xor_si128(self.2, _mm_clmulepi64_si128(a, b, 0x11));
        }
    }
    /// self += a k
    #[inline(always)]
    pub fn mack(&mut self, a: E, k: u64) {
        unsafe {
            let (a, k) = (a.v(), _mm_cvtsi64_si128(k as i64));
            self.0 = _mm_xor_si128(self.0, _mm_clmulepi64_si128(a, k, 0x00));
            self.1 = _mm_xor_si128(self.1, _mm_clmulepi64_si128(a, k, 0x01));
        }
    }
    #[inline(always)]
    pub fn red(self) -> E {
        unsafe {
            let h = reduce(self.2, _mm_unpackhi_epi64(self.2, self.2));
            let lo = _mm_xor_si128(self.0, _mm_clmulepi64_si128(h, _mm_cvtsi64_si128(W as i64), 0));
            let hi = _mm_xor_si128(self.1, self.2);
            std::mem::transmute(reduce(_mm_unpacklo_epi64(lo, hi), _mm_unpackhi_epi64(lo, hi)))
        }
    }
}

impl E {
    pub const ZERO: E = E(0, 0);
    pub const ONE: E = E(1, 0);
    #[inline(always)]
    fn v(self) -> __m128i {
        unsafe { std::mem::transmute(self) }
    }
    #[inline(always)]
    pub fn mulk(self, k: u64) -> E {
        unsafe {
            let (a, k) = (self.v(), _mm_cvtsi64_si128(k as i64));
            let (p, q) = (_mm_clmulepi64_si128(a, k, 0x00), _mm_clmulepi64_si128(a, k, 0x01));
            std::mem::transmute(reduce(_mm_unpacklo_epi64(p, q), _mm_unpackhi_epi64(p, q)))
        }
    }
    #[inline(always)]
    pub fn sq(self) -> E {
        self * self
    }
    /// self^(2^n)
    pub fn frob(self, n: usize) -> E {
        // x^(2^64) fixes K and sends z to z + 1
        let x = if n & 64 != 0 { E(self.0 ^ self.1, self.1) } else { self };
        (0..n % 64).fold(x, |x, _| x.sq())
    }
    /// self^(2^-n)
    pub fn root(self, n: usize) -> E {
        self.frob((128 - n % 128) % 128)
    }
    pub fn inv(self) -> E {
        let c = self.frob(64);
        c.mulk(kinv((self * c).0))
    }
    pub fn is_zero(self) -> bool {
        self == E::ZERO
    }
    #[inline(always)]
    pub fn byte(self, i: usize) -> usize {
        ((if i < 8 { self.0 } else { self.1 }) >> (8 * (i % 8)) & 255) as usize
    }
}
impl Add for E {
    type Output = E;
    #[inline(always)]
    fn add(self, o: E) -> E {
        E(self.0 ^ o.0, self.1 ^ o.1)
    }
}
impl AddAssign for E {
    #[inline(always)]
    fn add_assign(&mut self, o: E) {
        *self = *self + o;
    }
}
impl Mul for E {
    type Output = E;
    #[inline(always)]
    fn mul(self, o: E) -> E {
        let mut w = Wide::zero();
        w.mac(self, o);
        w.red()
    }
}
impl MulAssign for E {
    #[inline(always)]
    fn mul_assign(&mut self, o: E) {
        *self = *self * o;
    }
}

pub fn dot(a: &[E], b: &[E]) -> E {
    let mut w = Wide::zero();
    for (x, y) in a.iter().zip(b) {
        w.mac(*x, *y);
    }
    w.red()
}

/// The weights eq(r, i) for i < 2^len(r). The first coin goes with the lowest bit.
pub fn eq(r: &[E]) -> Vec<E> {
    let mut v = Vec::with_capacity(1 << r.len());
    v.push(E::ONE);
    for &x in r {
        for i in 0..v.len() {
            let h = v[i] * x;
            v[i] += h;
            v.push(h);
        }
    }
    v
}

/// Fixes the lowest variable of a table to r.
pub fn fold(v: &mut Vec<E>, r: E) {
    let n = v.len() / 2;
    for i in 0..n {
        v[i] = v[2 * i] + r * (v[2 * i] + v[2 * i + 1]);
    }
    v.truncate(n);
}

/// The point with number a: the sum of the basis elements at its bits.
pub fn point(a: usize) -> u64 {
    (0..32).filter(|i| a >> i & 1 == 1).fold(0, |s, i| s ^ CANTOR[i])
}

/// The first n basis polynomials at point x. Polynomial j is the product of point(x >> b) over the bits b of j.
pub fn basis_at(x: usize, n: usize) -> Vec<u64> {
    let mut v = vec![1];
    let mut b = 0;
    while v.len() < n {
        let h = point(x >> b);
        for i in 0..v.len().min(n - v.len()) {
            v.push(kmul(v[i], h));
        }
        b += 1;
    }
    v
}

/// From 128 coefficients to the values at the points base .. base + 128.
pub fn evaluate(c: &mut [E; 128], base: usize) {
    for b in (0..7).rev() {
        for o in (0..128).step_by(2 << b) {
            let t = point((base + o) >> b);
            for i in o..o + (1 << b) {
                let hi = c[i + (1 << b)];
                c[i] += hi.mulk(t);
                c[i + (1 << b)] = c[i] + hi;
            }
        }
    }
}

/// The inverse of evaluate at base 0.
pub fn interpolate(c: &mut [E; 128]) {
    for b in 0..7 {
        for o in (0..128).step_by(2 << b) {
            let t = point(o >> b);
            for i in o..o + (1 << b) {
                let hi = c[i] + c[i + (1 << b)];
                c[i + (1 << b)] = hi;
                c[i] += hi.mulk(t);
            }
        }
    }
}

/// A map that is linear over GF(2), as one table per input byte.
pub struct Linear(Vec<[E; 256]>);
impl Linear {
    /// images of the input bits, a multiple of eight of them
    pub fn new(images: &[E]) -> Linear {
        let table = |im: &[E]| {
            let mut t = [E::ZERO; 256];
            for v in 1..256usize {
                t[v] = t[v & (v - 1)] + im[v.trailing_zeros() as usize];
            }
            t
        };
        Linear(images.chunks(8).map(table).collect())
    }
    #[inline(always)]
    pub fn at(&self, x: E) -> E {
        self.0.iter().enumerate().fold(E::ZERO, |s, (i, t)| s + t[x.byte(i)])
    }
}

/// Generator j of the tower: t^(2^(2^j)) = t + 1.
pub fn tower(j: usize) -> E {
    if j < 6 {
        E(CANTOR[1 << j], 0)
    } else {
        E(0, 1)
    }
}

pub struct Tables {
    /// the symbol of two words: bit b counts the product of the generators t_i with bit (i + 3) mod 7 of b set
    pub symbol: Linear,
    /// tower_root[j][k] = t_j^(2^-k)
    pub tower_root: [[E; 128]; 7],
    /// x_frob[k][l] = (x^l)^(2^k), for k < 64
    pub x_frob: Vec<[u64; 64]>,
    /// z^(2^k)
    pub z_frob: [E; 128],
    /// symbol_root[k][b] = (symbol of bit b)^(2^-k)
    pub symbol_root: Vec<[E; 128]>,
}

pub fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let bit = |b: usize| (0..7).filter(|i| b >> ((i + 3) % 7) & 1 == 1).fold(E::ONE, |p, i| p * tower(i));
        let images: [E; 128] = std::array::from_fn(bit);
        let mut x_frob = vec![std::array::from_fn(|l| 1u64 << l)];
        for k in 0..63 {
            let next = x_frob[k].map(|x| kmul(x, x));
            x_frob.push(next);
        }
        Tables {
            symbol: Linear::new(&images),
            tower_root: std::array::from_fn(|j| std::array::from_fn(|k| tower(j).root(k))),
            x_frob,
            z_frob: std::array::from_fn(|k| E(0, 1).frob(k)),
            symbol_root: (0..128).map(|k| images.map(|x| x.root(k))).collect(),
        }
    })
}

/// The map x -> sum_k c[k] x^(2^k).
pub fn linearized(c: &[E; 128]) -> Linear {
    let t = tables();
    let mut images = vec![E::ZERO; 128];
    // x^l is fixed by the 64th power, so terms k and k + 64 share a factor
    let lo: [E; 64] = std::array::from_fn(|k| c[k] + c[k + 64]);
    let hi: [E; 64] = std::array::from_fn(|k| c[k] * t.z_frob[k] + c[k + 64] * t.z_frob[k + 64]);
    for l in 0..64 {
        let (mut a, mut b) = (Wide::zero(), Wide::zero());
        for k in 0..64 {
            a.mack(lo[k], t.x_frob[k][l]);
            b.mack(hi[k], t.x_frob[k][l]);
        }
        (images[l], images[64 + l]) = (a.red(), b.red());
    }
    Linear::new(&images)
}
