//! Four elements of the field of two words in one vector.
use super::*;
use crate::subfield::S2;

pub(super) type Z = __m512i;

enabled_inline! {
    pub(super) fn zz() -> Z {
        _mm512_setzero_si512()
    }
    pub(super) fn xr(a: Z, b: Z) -> Z {
        _mm512_xor_si512(a, b)
    }
    pub(super) fn x3(a: Z, b: Z, c: Z) -> Z {
        _mm512_ternarylogic_epi64::<0x96>(a, b, c)
    }
    /// In each 128 bits, word I & 1 of a times word I >> 4 of b.
    pub(super) fn cl<const I: i32>(a: Z, b: Z) -> Z {
        _mm512_clmulepi64_epi128::<I>(a, b)
    }
    pub(super) fn join(e: [S2; 4]) -> Z {
        // SAFETY: both types have 64 bytes, and each pattern of bits is a value of either.
        unsafe { core::mem::transmute(e) }
    }
    pub(super) fn split(v: Z) -> [S2; 4] {
        // SAFETY: as in join.
        unsafe { core::mem::transmute(v) }
    }
    pub(super) fn of_words(w: [u64; 8]) -> Z {
        // SAFETY: as in join.
        unsafe { core::mem::transmute(w) }
    }
    fn one(e: S2) -> __m128i {
        _mm_set_epi64x(e.0[1] as i64, e.0[0] as i64)
    }
    pub(super) fn splat(e: S2) -> Z {
        _mm512_broadcast_i32x4(one(e))
    }
    /// The elements i to i + 3 of t.
    pub(super) fn at(t: &[S2], i: usize) -> Z {
        let four = &t[i..i + 4];
        join([four[0], four[1], four[2], four[3]])
    }
    pub(super) fn put(t: &mut [S2], i: usize, v: Z) {
        t[i..i + 4].copy_from_slice(&split(v))
    }
    /// The first elements of t, at most four, then zeros.
    pub(super) fn head(t: &[S2]) -> Z {
        let mask = (0xffu32 >> (8 - 2 * t.len().min(4))) as u8;
        // SAFETY: the mask names at most two words for each element of t, and the load touches no other word.
        unsafe { _mm512_maskz_loadu_epi64(mask, t.as_ptr().cast()) }
    }
    /// The elements of t at four indices of i, from from on by step.
    pub(super) fn pick(t: &[S2], i: &[u32; 8], from: usize, step: usize) -> Z {
        let e = |k: usize| one(t[i[from + step * k] as usize]);
        let low = _mm256_inserti128_si256::<1>(_mm256_castsi128_si256(e(0)), e(1));
        let high = _mm256_inserti128_si256::<1>(_mm256_castsi128_si256(e(2)), e(3));
        _mm512_inserti64x4::<1>(_mm512_castsi256_si512(low), high)
    }
    /// Adds the elements of v where pick reads.
    pub(super) fn add_at(t: &mut [S2], i: &[u32; 8], from: usize, step: usize, v: Z) {
        for (k, e) in split(v).into_iter().enumerate() {
            t[i[from + step * k] as usize] += e
        }
    }
    pub(super) fn hsum(v: Z) -> S2 {
        let e = split(v);
        e[0] + e[1] + e[2] + e[3]
    }
    fn times_x(x: Z) -> Z {
        _mm512_or_si512(_mm512_slli_epi64::<1>(x), _mm512_srli_epi64::<63>(_mm512_bslli_epi128::<8>(x)))
    }
    /// In each 128 bits, the reductions of lo and of hi to K.
    pub(super) fn red(lo: Z, hi: Z) -> Z {
        let (l, h) = (_mm512_unpacklo_epi64(lo, hi), _mm512_unpackhi_epi64(lo, hi));
        let top = overflow(h);
        let v = xr(h, _mm512_add_epi64(h, h));
        x3(xr(l, top), v, _mm512_slli_epi64::<3>(v))
    }
    pub(super) fn mul(a: Z, b: Z) -> Z {
        let mut w = Sum::zero();
        w.add(a, b);
        w.close()
    }
    /// Lane j of the result is the sum of the four lanes of `v[j]`.
    pub(super) fn across(v: [Z; 4]) -> Z {
        let half = |a: Z, b: Z| xr(_mm512_shuffle_i64x2::<0x44>(a, b), _mm512_shuffle_i64x2::<0xee>(a, b));
        let (s, t) = (half(v[0], v[1]), half(v[2], v[3]));
        xr(_mm512_shuffle_i64x2::<0x88>(s, t), _mm512_shuffle_i64x2::<0xdd>(s, t))
    }
}

/// A sum of products in the three parts of Karatsuba.
#[derive(Clone, Copy)]
pub(super) struct Sum([Z; 3]);
impl Sum {
    enabled_inline! {
        pub(super) fn zero() -> Self {
            Self([zz(); 3])
        }
        pub(super) fn add(&mut self, a: Z, b: Z) {
            let mid = |x: Z| xr(x, _mm512_shuffle_epi32::<0x4e>(x));
            let w = self.0;
            self.0 = [xr(w[0], cl::<0x00>(a, b)), xr(w[1], cl::<0x11>(a, b)), xr(w[2], cl::<0x00>(mid(a), mid(b)))]
        }
        pub(super) fn limbs(self) -> [Z; 2] {
            let lo = xr(self.0[0], self.0[1]);
            [lo, x3(self.0[2], lo, times_x(self.0[1]))]
        }
        pub(super) fn close(self) -> Z {
            let [lo, hi] = self.limbs();
            red(lo, hi)
        }
    }
}
