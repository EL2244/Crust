//! Eight lanes of F_p and of F', multiplied with 52-bit products, and the transform of the digest's ring.
//! The fields are those of moraine-flat.md, section 2, and the ring `F_p[Z]/(Z^4096 + 1)` is that of section 4.
//!
//! One factor of each product is shifted up to fill 52 bits. The high half of the product is then its quotient by
//! 2^41, and the low half is its remainder times 2^11, so a sum of products needs one reduction at its end.
use aggregate_simd::isa::*;
use engine::boolean::arr::from_fn;
use engine::boolean::arr::map;
use engine::lattice::fq::V;
use engine::lattice::fq::mac;
use engine::lattice::fq::sp;
use engine::lattice::fq::vadd;
use engine::lattice::fq::vsub;
use engine::lattice::fq::vz;
use flat_verify::fp;
use flat_verify::fp::DEGREE;
use flat_verify::fp::Fp;
use flat_verify::fp::P;
use flat_verify::matrix;

/// The shift that lifts a value below p to fill 52 bits.
const SHIFT: u32 = 52 - fp::BITS;
const LOW_52: u64 = (1 << 52) - 1;

/// Eight words as one vector, one word a lane.
#[inline(always)]
pub fn lanes(x: [u64; 8]) -> V {
    // SAFETY: both types have 64 bytes, and every bit pattern is valid for both.
    unsafe { core::mem::transmute(x) }
}
/// The eight lanes of a vector as words.
#[inline(always)]
pub fn words(x: V) -> [u64; 8] {
    // SAFETY: both types have 64 bytes, and every bit pattern is valid for both.
    unsafe { core::mem::transmute(x) }
}
/// Eight values below 2^32, one a lane.
#[inline(always)]
pub fn lanes32(x: [u32; 8]) -> V {
    // SAFETY: both types have 32 bytes, and every bit pattern is valid for both.
    _mm512_cvtepu32_epi64(unsafe { core::mem::transmute::<[u32; 8], __m256i>(x) })
}
/// The low 32 bits of each lane.
#[inline(always)]
pub fn narrow(x: V) -> [u32; 8] {
    map(words(x), |w| w as u32)
}
/// Adds to acc the high 52 bits of each 104-bit product a b.
#[inline(always)]
fn high(acc: V, a: V, b: V) -> V {
    _mm512_madd52hi_epu64(acc, a, b)
}
/// Maps lanes in `[0, 2 m)` into `[0, m)`.
#[inline(always)]
fn below(x: V, m: u64) -> V {
    _mm512_min_epu64(x, vsub(x, sp(m)))
}
/// The sum a + b mod p, for lanes below p.
#[inline(always)]
pub fn add(a: V, b: V) -> V {
    below(vadd(a, b), P)
}
/// The difference a - b mod p, for lanes below p.
#[inline(always)]
pub fn sub(a: V, b: V) -> V {
    below(vsub(vadd(a, sp(P)), b), P)
}
/// A value below p, made ready as the second factor of a product.
#[derive(Clone, Copy)]
pub struct Shifted(V);
/// Shifts lanes below p up by SHIFT bits, so that they serve as second factors.
#[inline(always)]
pub fn shift(x: V) -> Shifted {
    Shifted(_mm512_slli_epi64::<SHIFT>(x))
}
/// Eight sums of products, kept as low and high halves until one reduction.
///
/// It holds 2^11 products of values below p, and a first factor below k p counts as k products.
#[derive(Clone, Copy)]
pub struct Sum {
    low: V,
    high: V,
}
impl Sum {
    /// The empty sum.
    #[inline(always)]
    pub fn zero() -> Self {
        Self { low: vz(), high: vz() }
    }
    /// The sum that starts at a value below p.
    #[inline(always)]
    pub fn of(x: V) -> Self {
        Self { low: shift(x).0, high: vz() }
    }
    /// Adds the product a b.
    #[inline(always)]
    pub fn add(&mut self, a: V, b: Shifted) {
        self.low = mac(self.low, a, b.0);
        self.high = high(self.high, a, b.0)
    }
    /// The sum mod p.
    #[inline(always)]
    pub fn reduce(self) -> V {
        // The high part is below 2^52, and 2^41 is GAP mod p.
        let gap = sp(fp::GAP << SHIFT);
        let low = _mm512_srli_epi64::<SHIFT>(mac(self.low, self.high, gap));
        let x = mac(low, high(vz(), self.high, gap), sp(fp::GAP));
        let rest = _mm512_and_si512(x, sp((1 << fp::BITS) - 1));
        below(mac(rest, _mm512_srli_epi64::<{ fp::BITS }>(x), sp(fp::GAP)), P)
    }
}

/// NONRESIDUE x, for lanes below p.
#[inline(always)]
fn times_nonresidue(x: V) -> V {
    let mut w = x;
    for _ in 1..fp::NONRESIDUE {
        w = add(w, x)
    }
    w
}
/// Eight elements of F', by coordinates.
#[derive(Clone, Copy)]
pub struct Fp8(
    /// Entry t holds coordinate t of the eight elements, one element a lane.
    pub [V; DEGREE],
);
/// Eight sums of products in F'.
///
/// A product of two elements counts as (DEGREE - 1) NONRESIDUE + 1 products of F_p: nine with X^5 - 2 and ten with
/// X^4 - 3.
#[derive(Clone, Copy)]
pub struct Sum8([Sum; DEGREE]);
/// Eight elements of F' as second factors.
#[derive(Clone, Copy)]
pub struct Shifted8([Shifted; DEGREE]);
impl Fp8 {
    /// Eight zeros.
    #[inline(always)]
    pub fn zero() -> Self {
        Self([vz(); DEGREE])
    }
    /// The element x in every lane.
    pub fn splat(x: Fp) -> Self {
        Self(x.0.map(sp))
    }
    /// The eight elements, in the order of their lanes.
    pub fn scatter(self) -> [Fp; 8] {
        let w = self.0.map(words);
        from_fn(|l| Fp(w.map(|c| c[l])))
    }
    /// The difference self - o, lane by lane.
    #[inline(always)]
    pub fn sub(self, o: Self) -> Self {
        Self(from_fn(|t| sub(self.0[t], o.0[t])))
    }
    /// The elements made ready as second factors.
    #[inline(always)]
    pub fn shift(self) -> Shifted8 {
        Shifted8(map(self.0, shift))
    }
    /// X times self.
    #[inline(always)]
    pub fn times_x(self) -> Self {
        Self(from_fn(|t| if t == 0 { times_nonresidue(self.0[DEGREE - 1]) } else { self.0[t - 1] }))
    }
    /// The product of self and o in F', lane by lane.
    #[inline(always)]
    pub fn mul(self, o: &Shifted8) -> Self {
        let mut s = Sum8::zero();
        s.add(self, o);
        s.reduce()
    }
    /// self + x (other - self).
    #[inline(always)]
    pub fn fold(self, other: Self, x: &Shifted8) -> Self {
        let mut s = Sum8::of(self);
        s.add(other.sub(self), x);
        s.reduce()
    }
    /// The sum of the eight elements.
    pub fn sum(self) -> Fp {
        self.scatter().into_iter().sum()
    }
}
impl Sum8 {
    /// The empty sum.
    #[inline(always)]
    pub fn zero() -> Self {
        Self([Sum::zero(); DEGREE])
    }
    /// The sum that starts at x.
    #[inline(always)]
    pub fn of(x: Fp8) -> Self {
        Self(map(x.0, Sum::of))
    }
    /// Adds a b.
    ///
    /// A wrapped first factor is below NONRESIDUE p and counts as that many products. So one call counts as at most
    /// (DEGREE - 1) NONRESIDUE + 1 products of F_p: 9 for `F_p[X]/(X^5 - 2)` and 10 for `F_p[X]/(X^4 - 3)`.
    #[inline(always)]
    pub fn add(&mut self, a: Fp8, b: &Shifted8) {
        const { assert!((DEGREE as u64 - 1) * fp::NONRESIDUE < 10) }
        let wrapped = map(a.0, |x| {
            let mut w = x;
            for _ in 1..fp::NONRESIDUE {
                w = vadd(w, x)
            }
            w
        });
        for t in 0..DEGREE {
            for (u, (once, wrapped)) in a.0.into_iter().zip(wrapped).enumerate() {
                if u <= t {
                    self.0[t].add(once, b.0[t - u])
                } else {
                    self.0[t].add(wrapped, b.0[t + DEGREE - u])
                }
            }
        }
    }
    /// Adds x b for lanes x of F_p.
    #[inline(always)]
    pub fn add_base(&mut self, x: V, b: &Shifted8) {
        for (s, b) in self.0.iter_mut().zip(b.0) {
            s.add(x, b)
        }
    }
    /// The eight sums, reduced to elements of F'.
    #[inline(always)]
    pub fn reduce(self) -> Fp8 {
        Fp8(map(self.0, Sum::reduce))
    }
}

/// The degree of the digest's ring.
const RING: usize = matrix::DEGREE;
/// a to the power e mod p, at compile time.
const fn power(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e != 0 {
        if e & 1 == 1 {
            r = fp::mulp(r, a)
        }
        a = fp::mulp(a, a);
        e >>= 1
    }
    r
}
/// A root of unity of order 8,192, since 3 is not a square mod p.
const ROOT: u64 = power(3, (P - 1) / (2 * RING as u64));
/// A constant factor w with floor(w 2^52 / p).
#[derive(Clone, Copy)]
struct Factor(u64, u64);
/// The factor w with its quotient.
const fn factor(w: u64) -> Factor {
    Factor(w, (((w as u128) << 52) / P as u128) as u64)
}
/// ROOT to the power of the index with its 12 bits reversed.
static TWIDDLES: [Factor; RING] = {
    assert!(power(ROOT, RING as u64) == P - 1);
    let (mut t, mut i, mut w) = ([Factor(0, 0); RING], 0, 1);
    while i < RING {
        t[((i as u16).reverse_bits() >> 4) as usize] = factor(w);
        w = fp::mulp(w, ROOT);
        i += 1
    }
    t
};
/// a w mod p in `[0, 2 p)`, for a below 2^52.
#[inline(always)]
fn times(a: V, w: Factor) -> V {
    let quotient = high(vz(), a, sp(w.1));
    _mm512_and_si512(mac(mac(vz(), a, sp(w.0)), quotient, sp((1 << 52) - P)), sp(LOW_52))
}
/// The transform of eight polynomials, one a lane, with coefficients below p.
///
/// Entry i becomes the value at ROOT^(2 r + 1), where r is i with its bits reversed.
pub fn transform(a: &mut [V]) {
    assert_eq!(a.len(), RING);
    // Each layer adds at most 2 p, so the values stay below 25 p and thus below 2^52.
    let (mut m, mut len) = (0, RING / 2);
    while len >= 1 {
        for block in a.chunks_exact_mut(2 * len) {
            m += 1;
            let (low, top) = block.split_at_mut(len);
            for (x, y) in low.iter_mut().zip(top) {
                let t = times(*y, TWIDDLES[m]);
                (*x, *y) = (vadd(*x, t), vsub(vadd(*x, sp(2 * P)), t))
            }
        }
        len /= 2
    }
    for x in a {
        *x = below(times(*x, const { factor(1) }), P)
    }
}
/// The transpose of the transform: entry t becomes the sum over i of a`[i]` times the t-th power of point i.
pub fn transposed(a: &mut [V]) {
    assert_eq!(a.len(), RING);
    let mut len = 1;
    while len < RING {
        for (b, block) in a.chunks_exact_mut(2 * len).enumerate() {
            let (low, top) = block.split_at_mut(len);
            for (x, y) in low.iter_mut().zip(top) {
                // Sums stay below 2 p, and differences below 4 p before the product brings them back.
                let difference = vsub(vadd(*x, sp(2 * P)), *y);
                (*x, *y) = (below(vadd(*x, *y), 2 * P), times(difference, TWIDDLES[RING / (2 * len) + b]))
            }
        }
        len *= 2
    }
    for x in a {
        *x = below(*x, P)
    }
}
/// Replaces x by 1/x in eight polynomials and divides them by the degree.
///
/// The transposed transform followed by this map is the inverse transform. This map followed by the transform is the
/// inverse of the transposed transform.
pub fn mirror(a: &mut [V]) {
    const INVERSE: u64 = power(RING as u64, P - 2);
    // In the ring, x^(-k) is -x^(4096 - k), so the reversed coefficients take the negated factor.
    a[1..].reverse();
    a[0] = below(times(a[0], const { factor(INVERSE) }), P);
    for x in &mut a[1..] {
        *x = below(times(*x, const { factor(P - INVERSE) }), P)
    }
}

#[cfg(test)]
mod tests;
