//! Vector kernels for field arithmetic: eight elements of `K` or `E` at once in 512-bit vectors.
//! `E8` holds eight elements of `E` limb by limb, and `Acc8` sums their products before one reduction.
//! `K` is the field of specs/aggregate-proof-system.md, section 1, and with `wide`, `E` is its `E_4`.
//! Without `wide`, `E` is `K[Y]/(Y^3 + Y + 1)`, which that specification does not define.
//! With the feature `wide`, `E` has degree 4 over `K`; without it, `E` has degree 3.
//! The intrinsics come from `aggregate_simd::isa`, and the buffers come from `aggregate_buffers`.
use crate::boolean::field::*;
pub use aggregate_simd::isa::*;
/// A 512-bit vector of eight 64-bit lanes.
pub type V = __m512i;
/// The vector with all bits zero.
#[inline(always)]
pub fn zero() -> V {
    _mm512_setzero_si512()
}
/// The XOR of `a` and `b`, which is their sum in `K`, lane by lane.
#[inline(always)]
pub fn xor(a: V, b: V) -> V {
    _mm512_xor_si512(a, b)
}
/// The XOR of `a`, `b` and `c` in one ternary-logic instruction.
#[inline(always)]
pub fn xor3(a: V, b: V, c: V) -> V {
    _mm512_ternarylogic_epi64::<0x96>(a, b, c)
}
/// The vector with `x` in each of its eight lanes.
#[inline(always)]
pub fn splat(x: u64) -> V {
    _mm512_set1_epi64(x as i64)
}
/// Reads the eight words at `p`, which need not be aligned.
///
/// # Safety
/// `p` must be valid for reads of eight `u64` words (64 bytes).
#[inline(always)]
pub unsafe fn load(p: *const u64) -> V {
    // SAFETY: the function's contract covers this unaligned read of 64 bytes at `p`, with no offset.
    unsafe { _mm512_loadu_si512(p as *const _) }
}
/// Writes the eight words of `v` at `p`, which need not be aligned.
///
/// # Safety
/// `p` must be valid for writes of eight `u64` words (64 bytes).
#[inline(always)]
pub unsafe fn store(p: *mut u64, v: V) {
    // SAFETY: the function's contract covers this unaligned write of 64 bytes at `p`, with no offset.
    unsafe { _mm512_storeu_si512(p as *mut _, v) }
}
/// In each 128-bit quarter, the carry-less product of the low words of `a` and `b`.
#[inline(always)]
pub fn cl0(a: V, b: V) -> V {
    _mm512_clmulepi64_epi128::<0x00>(a, b)
}
/// In each 128-bit quarter, the carry-less product of the high words of `a` and `b`.
#[inline(always)]
pub fn cl1(a: V, b: V) -> V {
    _mm512_clmulepi64_epi128::<0x11>(a, b)
}

/// Transposes an 8x8 matrix of words: lane `j` of output `i` is lane `i` of input `j`.
#[inline(always)]
pub fn transpose8x8_q(r: [V; 8]) -> [V; 8] {
    let a: [V; 8] = [
        _mm512_unpacklo_epi64(r[0], r[1]),
        _mm512_unpackhi_epi64(r[0], r[1]),
        _mm512_unpacklo_epi64(r[2], r[3]),
        _mm512_unpackhi_epi64(r[2], r[3]),
        _mm512_unpacklo_epi64(r[4], r[5]),
        _mm512_unpackhi_epi64(r[4], r[5]),
        _mm512_unpacklo_epi64(r[6], r[7]),
        _mm512_unpackhi_epi64(r[6], r[7]),
    ];
    let b: [V; 8] = [
        _mm512_shuffle_i64x2::<0x88>(a[0], a[2]),
        _mm512_shuffle_i64x2::<0x88>(a[1], a[3]),
        _mm512_shuffle_i64x2::<0xdd>(a[0], a[2]),
        _mm512_shuffle_i64x2::<0xdd>(a[1], a[3]),
        _mm512_shuffle_i64x2::<0x88>(a[4], a[6]),
        _mm512_shuffle_i64x2::<0x88>(a[5], a[7]),
        _mm512_shuffle_i64x2::<0xdd>(a[4], a[6]),
        _mm512_shuffle_i64x2::<0xdd>(a[5], a[7]),
    ];
    [
        _mm512_shuffle_i64x2::<0x88>(b[0], b[4]),
        _mm512_shuffle_i64x2::<0x88>(b[1], b[5]),
        _mm512_shuffle_i64x2::<0x88>(b[2], b[6]),
        _mm512_shuffle_i64x2::<0x88>(b[3], b[7]),
        _mm512_shuffle_i64x2::<0xdd>(b[0], b[4]),
        _mm512_shuffle_i64x2::<0xdd>(b[1], b[5]),
        _mm512_shuffle_i64x2::<0xdd>(b[2], b[6]),
        _mm512_shuffle_i64x2::<0xdd>(b[3], b[7]),
    ]
}
/// Reduces eight 128-bit carry-less products to elements of `K`, modulo `X^64 + X^4 + X^3 + X + 1`.
/// `e` holds the products for lanes 0, 2, 4 and 6, and `o` holds those for lanes 1, 3, 5 and 7.
/// This is the order that `cl0` and `cl1` give, and the result holds the elements in lane order.
#[inline(always)]
pub fn reduce8(e: V, o: V) -> V {
    let lo = _mm512_unpacklo_epi64(e, o);
    let hi = _mm512_unpackhi_epi64(e, o);
    let t =
        xor3(hi, _mm512_srli_epi64::<63>(hi), xor(_mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<60>(hi)));
    xor3(xor3(lo, t, _mm512_slli_epi64::<1>(t)), _mm512_slli_epi64::<3>(t), _mm512_slli_epi64::<4>(t))
}
/// The eight products in `K` of the lanes of `a` and `b`.
#[inline(always)]
pub fn kmul8(a: V, b: V) -> V {
    reduce8(cl0(a, b), cl1(a, b))
}

/// Eight elements of `E` in limb-sliced form: vector `l` holds limb `l` of each element.
#[derive(Copy, Clone)]
#[repr(C, align(64))]
pub struct E8(pub [V; ED]);
/// The number of Karatsuba operands of a product in `E`: 6 at degree 3, and 9 at degree 4.
pub const KARA: usize = if ED == 4 { 9 } else { 6 };
/// The Karatsuba operands of eight elements: the limbs, then the sums of limbs that a product needs.
#[cfg(not(feature = "wide"))]
#[inline(always)]
pub fn kara(a: E8) -> [V; KARA] {
    let a = a.0;
    [a[0], a[1], a[2], xor(a[0], a[1]), xor(a[0], a[2]), xor(a[1], a[2])]
}
/// The Karatsuba operands of eight elements: the limbs, then the sums of limbs that a product needs.
#[cfg(feature = "wide")]
#[inline(always)]
pub fn kara(a: E8) -> [V; KARA] {
    let a = a.0;
    let (u, v) = (xor(a[0], a[1]), xor(a[2], a[3]));
    [a[0], a[1], a[2], a[3], u, v, xor(a[0], a[2]), xor(a[1], a[3]), xor(u, v)]
}
/// Multiplies each lane by `X` in `K`.
#[inline(always)]
pub fn mulx8(a: V) -> V {
    _mm512_ternarylogic_epi64::<0x78>(_mm512_add_epi64(a, a), _mm512_srai_epi64::<63>(a), splat(0x1b))
}
/// Multiplies each 128-bit quarter, a polynomial of degree below 127, by `X`.
#[cfg(feature = "wide")]
#[inline(always)]
fn shl128(a: V) -> V {
    _mm512_shldi_epi64::<1>(a, _mm512_bslli_epi128::<8>(a))
}
/// Reduces coefficients of `Y^0` to `Y^6` by `Y^4 = Y^3 + (X + 1) Y + 1`; `mx` multiplies by `X`.
#[cfg(feature = "wide")]
#[inline(always)]
fn fold_y(c: [V; 7], mx: impl Fn(V) -> V) -> [V; 4] {
    let t = xor(c[5], c[6]);
    let u = xor(t, c[4]);
    [xor(c[0], u), xor3(c[1], c[4], mx(u)), xor3(c[2], c[5], mx(t)), xor(xor3(c[3], c[4], c[5]), mx(c[6]))]
}
/// An unreduced sum of products of `E8` values.
/// Entries `2 i` and `2 i + 1` hold the carry-less products of operand `i` in the even and the odd lanes.
#[derive(Copy, Clone)]
pub struct Acc8(pub [V; 2 * KARA]);
impl Default for Acc8 {
    #[inline(always)]
    fn default() -> Self {
        Self::new()
    }
}
impl Acc8 {
    /// The empty sum.
    #[inline(always)]
    pub fn new() -> Self {
        Self([zero(); 2 * KARA])
    }
    /// Adds the lane-wise product of `a` and `b` without reducing it.
    #[inline(always)]
    pub fn add_prod(&mut self, a: E8, b: E8) {
        let (x, y) = (kara(a), kara(b));
        for i in 0..KARA {
            self.0[2 * i] = xor(self.0[2 * i], cl0(x[i], y[i]));
            self.0[2 * i + 1] = xor(self.0[2 * i + 1], cl1(x[i], y[i]));
        }
    }
    /// Reduces the sum to eight elements of `E`: first in `Y`, then modulo the polynomial of `K`.
    #[cfg(feature = "wide")]
    #[inline(always)]
    pub fn reduce(self) -> E8 {
        let s = self.0;
        let f = |k: usize| {
            let p = |i: usize| s[2 * i + k];
            let (l1, h1) = (xor3(p(0), p(1), p(4)), xor3(p(2), p(3), p(5)));
            fold_y(
                [
                    p(0),
                    l1,
                    xor(xor3(p(0), p(1), p(2)), p(6)),
                    xor3(xor3(p(6), p(7), p(8)), l1, h1),
                    xor(xor3(p(1), p(2), p(3)), p(7)),
                    h1,
                    p(3),
                ],
                shl128,
            )
        };
        let (e, o) = (f(0), f(1));
        E8(crate::boolean::arr::from_fn(|i| reduce8(e[i], o[i])))
    }
    /// Reduces the sum to eight elements of `E`: first in `Y`, then modulo the polynomial of `K`.
    #[cfg(not(feature = "wide"))]
    #[inline(always)]
    pub fn reduce(self) -> E8 {
        let s = self.0;
        let f = |k: usize| {
            let (p0, p1, p2, q01, q02, q12) = (s[k], s[2 + k], s[4 + k], s[6 + k], s[8 + k], s[10 + k]);
            // The coefficients c0 + c3, c1 + c3 + c4 and c2 + c4, with the Karatsuba corrections cancelled.
            [xor(xor3(p0, p1, p2), q12), xor3(p0, q01, q12), xor3(p0, p1, q02)]
        };
        let (e, o) = (f(0), f(1));
        E8([reduce8(e[0], o[0]), reduce8(e[1], o[1]), reduce8(e[2], o[2])])
    }
}
impl E8 {
    /// Eight zero elements.
    #[inline(always)]
    pub fn zero() -> Self {
        Self([zero(); ED])
    }
    /// Eight copies of `e`.
    #[inline(always)]
    pub fn splat(e: E) -> Self {
        Self(crate::boolean::arr::map(e.0, splat))
    }
    /// The lane-wise sum.
    #[inline(always)]
    #[expect(
        clippy::should_implement_trait,
        reason = "lane-wise field addition, called by name; E8 implements no operator traits"
    )]
    pub fn add(self, o: Self) -> Self {
        Self(crate::boolean::arr::from_fn(|l| xor(self.0[l], o.0[l])))
    }
    /// The lane-wise square.
    #[cfg(not(feature = "wide"))]
    #[inline(always)]
    pub fn sqr(self) -> Self {
        let p = self.0;
        let (p1, p2) = (kmul8(p[1], p[1]), kmul8(p[2], p[2]));
        Self([kmul8(p[0], p[0]), p2, xor(p1, p2)])
    }
    /// The lane-wise square.
    #[cfg(feature = "wide")]
    #[inline(always)]
    pub fn sqr(self) -> Self {
        let p = crate::boolean::arr::map(self.0, |l| kmul8(l, l));
        Self(fold_y([p[0], zero(), p[1], zero(), p[2], zero(), p[3]], mulx8))
    }
    /// Loads the eight consecutive elements of `e` into limb-sliced form; panics unless `e` holds exactly
    /// eight.
    #[inline(always)]
    pub fn load_aos(e: &[E]) -> Self {
        assert!(e.len() == 8);
        // SAFETY: `e` holds eight elements of `ED` words each, with no padding,
        // so the loads read words 0 to `8 ED - 1` of its memory.
        unsafe {
            let p = e.as_ptr() as *const u64;
            #[cfg(not(feature = "wide"))]
            {
                let (a, b, c) = (load(p), load(p.add(8)), load(p.add(16)));
                let f = |k: i64| {
                    let i =
                        _mm512_add_epi64(_mm512_set_epi64(21, 18, 15, 12, 9, 6, 3, 0), _mm512_set1_epi64(k));
                    let lo = _mm512_permutex2var_epi64(a, i, b);
                    _mm512_mask_permutexvar_epi64(lo, _mm512_cmpge_epi64_mask(i, _mm512_set1_epi64(16)), i, c)
                };
                Self([f(0), f(1), f(2)])
            }
            #[cfg(feature = "wide")]
            {
                let (a, b, c, d) = (load(p), load(p.add(8)), load(p.add(16)), load(p.add(24)));
                let (i, j) = (
                    _mm512_setr_epi64(0, 4, 8, 12, 1, 5, 9, 13),
                    _mm512_setr_epi64(2, 6, 10, 14, 3, 7, 11, 15),
                );
                let (u0, u1, v0, v1) = (
                    _mm512_permutex2var_epi64(a, i, b),
                    _mm512_permutex2var_epi64(a, j, b),
                    _mm512_permutex2var_epi64(c, i, d),
                    _mm512_permutex2var_epi64(c, j, d),
                );
                Self([
                    _mm512_shuffle_i64x2::<0x44>(u0, v0),
                    _mm512_shuffle_i64x2::<0xee>(u0, v0),
                    _mm512_shuffle_i64x2::<0x44>(u1, v1),
                    _mm512_shuffle_i64x2::<0xee>(u1, v1),
                ])
            }
        }
    }
    /// Writes the eight elements at `p` as `8 ED` consecutive words, the inverse of `load_aos`.
    ///
    /// # Safety
    /// `p` must be valid for writes of eight `E` values.
    #[inline(always)]
    pub unsafe fn store_aos(self, p: *mut E) {
        // SAFETY: the function's contract covers eight `E` values, which are `8 ED` words, and the stores
        // write words 0 to `8 ED - 1`. Each transmute turns eight `i64` into a vector of the same 64 bytes.
        unsafe {
            let q = p as *mut u64;
            #[cfg(not(feature = "wide"))]
            {
                let [a, b, c] = self.0;
                let f = |i: [i64; 8], j: [i64; 8]| {
                    _mm512_permutex2var_epi64(
                        _mm512_permutex2var_epi64(a, core::mem::transmute::<[i64; 8], __m512i>(i), b),
                        core::mem::transmute::<[i64; 8], __m512i>(j),
                        c,
                    )
                };
                store(q, f([0, 8, 0, 1, 9, 0, 2, 10], [0, 1, 8, 3, 4, 9, 6, 7]));
                store(q.add(8), f([0, 3, 11, 0, 4, 12, 0, 5], [10, 1, 2, 11, 4, 5, 12, 7]));
                store(q.add(16), f([13, 0, 6, 14, 0, 7, 15, 0], [0, 13, 2, 3, 14, 5, 6, 15]));
            }
            #[cfg(feature = "wide")]
            {
                let [a, b, c, d] = self.0;
                let (u0, v0, u1, v1) = (
                    _mm512_shuffle_i64x2::<0x44>(a, b),
                    _mm512_shuffle_i64x2::<0xee>(a, b),
                    _mm512_shuffle_i64x2::<0x44>(c, d),
                    _mm512_shuffle_i64x2::<0xee>(c, d),
                );
                let (i, j) = (
                    _mm512_setr_epi64(0, 4, 8, 12, 1, 5, 9, 13),
                    _mm512_setr_epi64(2, 6, 10, 14, 3, 7, 11, 15),
                );
                store(q, _mm512_permutex2var_epi64(u0, i, u1));
                store(q.add(8), _mm512_permutex2var_epi64(u0, j, u1));
                store(q.add(16), _mm512_permutex2var_epi64(v0, i, v1));
                store(q.add(24), _mm512_permutex2var_epi64(v0, j, v1));
            }
        }
    }
    /// The lane-wise product.
    #[inline(always)]
    #[expect(
        clippy::should_implement_trait,
        reason = "lane-wise field multiplication, called by name; E8 implements no operator traits"
    )]
    pub fn mul(self, o: Self) -> Self {
        let mut a = Acc8::new();
        a.add_prod(self, o);
        a.reduce()
    }
    /// Multiplies each element by the element of `K` in the same lane of `k`.
    #[inline(always)]
    pub fn mul_k(self, k: V) -> Self {
        Self(crate::boolean::arr::map(self.0, |l| kmul8(l, k)))
    }
    /// The first eight elements of `e`; panics if `e` has fewer.
    pub fn from_slice(e: &[E]) -> Self {
        let l = |k: usize| -> V {
            let a: [u64; 8] = crate::boolean::arr::from_fn(|i| e[i].0[k]);
            // SAFETY: `a` is an array of eight words.
            unsafe { load(a.as_ptr()) }
        };
        Self(crate::boolean::arr::from_fn(l))
    }
    /// The eight elements in lane order.
    pub fn to_array(self) -> [E; 8] {
        // SAFETY: `[V; ED]` and `[[u64; 8]; ED]` have the same size, and every bit pattern is valid for both.
        let a: [[u64; 8]; ED] = unsafe { core::mem::transmute(self.0) };
        crate::boolean::arr::from_fn(|i| E(crate::boolean::arr::from_fn(|l| a[l][i])))
    }
    /// The sum of the eight elements.
    pub fn hsum(self) -> E {
        self.to_array().into_iter().sum()
    }
}
pub use aggregate_buffers::Buf;
pub use aggregate_buffers::Pod;
// SAFETY: `E` wraps `ED` words and has no padding.
unsafe impl Pod for E {}
// SAFETY: `E8` wraps `ED` vectors of 64 bytes, aligned to 64, and has no padding.
unsafe impl Pod for E8 {}
