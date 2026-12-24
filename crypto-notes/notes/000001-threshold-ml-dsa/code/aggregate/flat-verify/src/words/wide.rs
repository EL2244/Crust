//! The `Words` kernel on AVX-512: eight 64-bit lanes in one register, with 52-bit multiply-accumulate.
//! Its readers spread groups of three or five bytes into lanes.
//! The module is compiled only where the build has every feature that its intrinsics need.
#![allow(unsafe_code, reason = "vector instructions")]
use super::Words;
use core::arch::x86_64::*;

/// Eight 64-bit lanes in one AVX-512 register.
#[derive(Clone, Copy)]
pub struct Wide(__m512i);
/// Wraps one intrinsic that works on registers alone.
macro_rules! op {
    ($e:expr) => {
        // SAFETY: the build has the intrinsic's features, and the intrinsic touches no memory.
        Wide(unsafe { $e })
    };
}
/// The byte permutes that spread groups of bytes into lanes, with the masks that clear each lane's other bytes.
#[derive(Clone, Copy)]
pub struct Reader {
    threes: [Wide; 2],
    fives: Wide,
    masks: [u64; 2],
}
/// Loads 64 bytes into one register.
#[inline(always)]
fn bytes(b: &[u8; 64]) -> Wide {
    // SAFETY: b is 64 readable bytes, and the load needs no alignment.
    Wide(unsafe { _mm512_loadu_si512(b.as_ptr().cast()) })
}
impl Words for Wide {
    #[inline(always)]
    fn splat(x: u64) -> Self {
        op!(_mm512_set1_epi64(x as i64))
    }
    #[inline(always)]
    fn load(a: &[u64; 8]) -> Self {
        // SAFETY: both types are 64 bytes, and every bit pattern is valid for each.
        Self(unsafe { core::mem::transmute::<[u64; 8], __m512i>(*a) })
    }
    #[inline(always)]
    fn words(self) -> [u64; 8] {
        // SAFETY: both types are 64 bytes, and every bit pattern is valid for each.
        unsafe { core::mem::transmute::<__m512i, [u64; 8]>(self.0) }
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        op!(_mm512_add_epi64(self.0, o.0))
    }
    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        op!(_mm512_sub_epi64(self.0, o.0))
    }
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        op!(_mm512_and_si512(self.0, o.0))
    }
    #[inline(always)]
    fn min(self, o: Self) -> Self {
        op!(_mm512_min_epu64(self.0, o.0))
    }
    #[inline(always)]
    fn or(self, o: Self) -> Self {
        op!(_mm512_or_si512(self.0, o.0))
    }
    #[inline(always)]
    fn shl(self, k: usize) -> Self {
        op!(_mm512_sllv_epi64(self.0, Self::splat(k as u64).0))
    }
    #[inline(always)]
    fn shr(self, k: usize) -> Self {
        op!(_mm512_srlv_epi64(self.0, Self::splat(k as u64).0))
    }
    #[inline(always)]
    fn mac(self, a: Self, b: Self) -> Self {
        self.mac_low(a, b)
    }
    #[inline(always)]
    fn mac_low(self, a: Self, b: Self) -> Self {
        op!(_mm512_madd52lo_epu64(self.0, a.0, b.0))
    }
    #[inline(always)]
    fn mac_high(self, a: Self, b: Self) -> Self {
        op!(_mm512_madd52hi_epu64(self.0, a.0, b.0))
    }
    type Long = [Self; 2];
    #[inline(always)]
    fn long(start: Self) -> Self::Long {
        [start, Self::splat(0)]
    }
    #[inline(always)]
    fn long_mac(sum: &mut Self::Long, a: Self, w: u64) {
        // The first part gathers the low 52 bits of each product, and the second part the bits above them.
        *sum = [sum[0].mac_low(a, Self::splat(w)), sum[1].mac_high(a, Self::splat(w))]
    }
    #[inline(always)]
    fn long_parts(sum: Self::Long) -> [Self; 2] {
        sum
    }
    #[inline(always)]
    fn bytes(b: &[u8; 8]) -> Self {
        op!(_mm512_cvtepu8_epi64(_mm_cvtsi64_si128(i64::from_le_bytes(*b))))
    }
    type Reader = Reader;
    #[inline(always)]
    fn reader() -> Reader {
        // Lane k takes five consecutive bytes from first + step k on; a mask then keeps three or five of them.
        let from = |first: u64, step: u64| {
            Self::load(&core::array::from_fn(|k| (first + step * k as u64) * 0x01_0101_0101 + 0x04_0302_0100))
        };
        Reader {
            threes: [from(0, 3), from(24, 3)],
            fives: from(0, 5),
            // Hiding the masks' values keeps each permute in its form with one source, which runs faster.
            masks: core::hint::black_box([0x0707_0707_0707_0707, 0x1f1f_1f1f_1f1f_1f1f]),
        }
    }
    #[inline(always)]
    fn threes(r: Reader, b: &[u8; 64]) -> [Self; 2] {
        // Two registers take 16 groups of three bytes, the first 48 bytes of b.
        let (b, [low, high]) = (bytes(b), r.threes);
        [
            op!(_mm512_maskz_permutexvar_epi8(r.masks[0], low.0, b.0)),
            op!(_mm512_maskz_permutexvar_epi8(r.masks[0], high.0, b.0)),
        ]
    }
    #[inline(always)]
    fn fives(r: Reader, b: &[u8; 64], top: u8) -> Self {
        // Eight groups of five bytes fill the lanes; bit 40 is then set in each lane that top names.
        let v = op!(_mm512_maskz_permutexvar_epi8(r.masks[1], r.fives.0, bytes(b).0));
        op!(_mm512_mask_or_epi64(v.0, top, v.0, Self::splat(1 << 40).0))
    }
    #[inline(always)]
    fn fetch(bytes: &[u8], at: usize) {
        // SAFETY: a prefetch reads nothing into the program and cannot fault at any address.
        unsafe { _mm_prefetch::<_MM_HINT_T1>(bytes.as_ptr().wrapping_add(at).cast()) }
    }
}
