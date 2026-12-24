//! Sixteen lanes of u32 with AVX-512 and eight with AVX2. A product multiplies the even and the odd lanes
//! apart and puts the high halves back in their lanes. Values of these types are made only below rows512 and
//! rows256, which enable the instructions.
use crate::register::fq::Md;
use crate::register::fq::P2;
use crate::register::fq::Q;
use crate::register::lanes::Columns;
use crate::register::lanes::Scratch2;
use crate::register::lanes::rows_with;
use crate::register::v32::V32;
use core::arch::x86_64::*;

#[derive(Clone, Copy)]
pub(crate) struct Z<const M: u32 = Q>(__m512i);
#[derive(Clone, Copy)]
pub(crate) struct Y<const M: u32 = Q>(__m256i);

/// Reduces the sums of the even lanes and of the odd lanes, each below 2^63.
///
/// # Safety
/// The processor executes AVX-512 F.
#[inline(always)]
unsafe fn redc512(md: Md, e: __m512i, o: __m512i) -> __m512i {
    // SAFETY: the caller's processor executes AVX-512 F.
    unsafe {
        let (q, qn) = (_mm512_set1_epi64(md.m as i64), _mm512_set1_epi64(md.qn as i64));
        let e = _mm512_add_epi64(e, _mm512_mul_epu32(_mm512_mul_epu32(e, qn), q));
        let o = _mm512_add_epi64(o, _mm512_mul_epu32(_mm512_mul_epu32(o, qn), q));
        // The results are the high halves: those of the even lanes move down.
        _mm512_mask_blend_epi32(0xaaaa, _mm512_srli_epi64::<32>(e), o)
    }
}
/// redc512 on eight lanes.
///
/// # Safety
/// The processor executes AVX2.
#[inline(always)]
unsafe fn redc256(md: Md, e: __m256i, o: __m256i) -> __m256i {
    // SAFETY: the caller's processor executes AVX2.
    unsafe {
        let (q, qn) = (_mm256_set1_epi64x(md.m as i64), _mm256_set1_epi64x(md.qn as i64));
        let e = _mm256_add_epi64(e, _mm256_mul_epu32(_mm256_mul_epu32(e, qn), q));
        let o = _mm256_add_epi64(o, _mm256_mul_epu32(_mm256_mul_epu32(o, qn), q));
        _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(e), o)
    }
}

impl<const M: u32> V32 for Z<M> {
    const W: usize = 16;
    const MD: Md = Md::of(M);
    type Acc = (__m512i, __m512i);
    #[inline(always)]
    fn load(p: &[u32], at: usize) -> Self {
        // SAFETY: AVX-512 F, and the slice has the words that the access touches.
        unsafe { Self(_mm512_loadu_si512(p[at..at + 16].as_ptr().cast())) }
    }
    #[inline(always)]
    fn store(self, p: &mut [u32], at: usize) {
        // SAFETY: AVX-512 F, and the slice has the words that the access touches.
        unsafe { _mm512_storeu_si512(p[at..at + 16].as_mut_ptr().cast(), self.0) }
    }
    #[inline(always)]
    fn splat(x: u32) -> Self {
        // SAFETY: AVX-512 F.
        unsafe { Self(_mm512_set1_epi32(x as i32)) }
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        // SAFETY: AVX-512 F.
        unsafe { Self(_mm512_add_epi32(self.0, b.0)) }
    }
    #[inline(always)]
    fn sub(self, b: Self) -> Self {
        // SAFETY: AVX-512 F.
        unsafe { Self(_mm512_sub_epi32(self.0, b.0)) }
    }
    #[inline(always)]
    fn mont(self, b: Self) -> Self {
        // SAFETY: AVX-512 F.
        unsafe {
            let e = _mm512_mul_epu32(self.0, b.0);
            let o = _mm512_mul_epu32(_mm512_srli_epi64::<32>(self.0), _mm512_srli_epi64::<32>(b.0));
            Self(redc512(Self::MD, e, o))
        }
    }
    #[inline(always)]
    fn mont_s(self, b: Self) -> Self {
        // SAFETY: AVX-512 F.
        unsafe {
            Self(redc512(
                Self::MD,
                _mm512_mul_epu32(self.0, b.0),
                _mm512_mul_epu32(_mm512_srli_epi64::<32>(self.0), b.0),
            ))
        }
    }
    #[inline(always)]
    fn lower(self) -> Self {
        // SAFETY: AVX-512 F.
        unsafe {
            let mut x = self.0;
            for _ in 0..if M == Q { 1 } else { 2 } {
                let h = _mm512_srli_epi32::<23>(x);
                let l = _mm512_and_si512(x, _mm512_set1_epi32(0x7f_ffff));
                let up = if M == Q { _mm512_slli_epi32::<13>(h) } else { _mm512_slli_epi32::<17>(h) };
                x = _mm512_add_epi32(l, _mm512_sub_epi32(up, h))
            }
            Self(x)
        }
    }
    #[inline(always)]
    fn canon(self) -> Self {
        // x - M wraps above x when x < M, so the minimum picks the right one.
        // SAFETY: AVX-512 F.
        unsafe { Self(_mm512_min_epu32(self.0, _mm512_sub_epi32(self.0, _mm512_set1_epi32(M as i32)))) }
    }
    #[inline(always)]
    fn acc_zero() -> Self::Acc {
        // SAFETY: AVX-512 F.
        unsafe { (_mm512_setzero_si512(), _mm512_setzero_si512()) }
    }
    #[inline(always)]
    fn acc_mac(acc: Self::Acc, a: Self, b: Self) -> Self::Acc {
        // SAFETY: AVX-512 F; b is a splat, as for mont_s.
        unsafe {
            (
                _mm512_add_epi64(acc.0, _mm512_mul_epu32(a.0, b.0)),
                _mm512_add_epi64(acc.1, _mm512_mul_epu32(_mm512_srli_epi64::<32>(a.0), b.0)),
            )
        }
    }
    #[inline(always)]
    fn acc_redc(acc: Self::Acc) -> Self {
        // SAFETY: AVX-512 F.
        unsafe { Self(redc512(Self::MD, acc.0, acc.1)) }
    }
}

impl<const M: u32> V32 for Y<M> {
    const W: usize = 8;
    const MD: Md = Md::of(M);
    type Acc = (__m256i, __m256i);
    #[inline(always)]
    fn load(p: &[u32], at: usize) -> Self {
        // SAFETY: AVX2, and the slice has the words that the access touches.
        unsafe { Self(_mm256_loadu_si256(p[at..at + 8].as_ptr().cast())) }
    }
    #[inline(always)]
    fn store(self, p: &mut [u32], at: usize) {
        // SAFETY: AVX2, and the slice has the words that the access touches.
        unsafe { _mm256_storeu_si256(p[at..at + 8].as_mut_ptr().cast(), self.0) }
    }
    #[inline(always)]
    fn splat(x: u32) -> Self {
        // SAFETY: AVX2.
        unsafe { Self(_mm256_set1_epi32(x as i32)) }
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        // SAFETY: AVX2.
        unsafe { Self(_mm256_add_epi32(self.0, b.0)) }
    }
    #[inline(always)]
    fn sub(self, b: Self) -> Self {
        // SAFETY: AVX2.
        unsafe { Self(_mm256_sub_epi32(self.0, b.0)) }
    }
    #[inline(always)]
    fn mont(self, b: Self) -> Self {
        // SAFETY: AVX2.
        unsafe {
            let e = _mm256_mul_epu32(self.0, b.0);
            let o = _mm256_mul_epu32(_mm256_srli_epi64::<32>(self.0), _mm256_srli_epi64::<32>(b.0));
            Self(redc256(Self::MD, e, o))
        }
    }
    #[inline(always)]
    fn mont_s(self, b: Self) -> Self {
        // SAFETY: AVX2; b is a splat, as for Z.
        unsafe {
            Self(redc256(
                Self::MD,
                _mm256_mul_epu32(self.0, b.0),
                _mm256_mul_epu32(_mm256_srli_epi64::<32>(self.0), b.0),
            ))
        }
    }
    #[inline(always)]
    fn lower(self) -> Self {
        // SAFETY: AVX2.
        unsafe {
            let mut x = self.0;
            for _ in 0..if M == Q { 1 } else { 2 } {
                let h = _mm256_srli_epi32::<23>(x);
                let l = _mm256_and_si256(x, _mm256_set1_epi32(0x7f_ffff));
                let up = if M == Q { _mm256_slli_epi32::<13>(h) } else { _mm256_slli_epi32::<17>(h) };
                x = _mm256_add_epi32(l, _mm256_sub_epi32(up, h))
            }
            Self(x)
        }
    }
    #[inline(always)]
    fn canon(self) -> Self {
        // SAFETY: AVX2.
        unsafe { Self(_mm256_min_epu32(self.0, _mm256_sub_epi32(self.0, _mm256_set1_epi32(M as i32)))) }
    }
    #[inline(always)]
    fn acc_zero() -> Self::Acc {
        // SAFETY: AVX2.
        unsafe { (_mm256_setzero_si256(), _mm256_setzero_si256()) }
    }
    #[inline(always)]
    fn acc_mac(acc: Self::Acc, a: Self, b: Self) -> Self::Acc {
        // SAFETY: AVX2; b is a splat.
        unsafe {
            (
                _mm256_add_epi64(acc.0, _mm256_mul_epu32(a.0, b.0)),
                _mm256_add_epi64(acc.1, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a.0), b.0)),
            )
        }
    }
    #[inline(always)]
    fn acc_redc(acc: Self::Acc) -> Self {
        // SAFETY: AVX2.
        unsafe { Self(redc256(Self::MD, acc.0, acc.1)) }
    }
}

/// The kernel of a coset on AVX-512.
///
/// # Safety
/// The processor executes AVX-512 F.
#[target_feature(enable = "avx512f,avx2")]
pub(crate) unsafe fn rows512<const PR: usize, const CODE: u64>(
    level: u8,
    msg: &Columns<PR, CODE>,
    k: usize,
    work: &mut Scratch2<PR>,
    f: &mut dyn FnMut(usize, &[u32]),
) {
    assert_eq!(level, 3, "the AVX-512 kernel on another level");
    rows_with::<Z, Z<P2>, 1, Y, 1, PR, CODE>(msg, k, work, f)
}
/// The kernel of a coset on AVX2.
///
/// # Safety
/// The processor executes AVX2.
#[target_feature(enable = "avx2")]
pub(crate) unsafe fn rows256<const PR: usize, const CODE: u64>(
    level: u8,
    msg: &Columns<PR, CODE>,
    k: usize,
    work: &mut Scratch2<PR>,
    f: &mut dyn FnMut(usize, &[u32]),
) {
    assert_eq!(level, 2, "the AVX2 kernel on another level");
    rows_with::<Y, Y<P2>, 2, Y, 1, PR, CODE>(msg, k, work, f)
}
