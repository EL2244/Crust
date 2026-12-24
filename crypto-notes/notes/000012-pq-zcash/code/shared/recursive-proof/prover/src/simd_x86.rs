//! The types V and X on x86-64.
use std::arch::x86_64::*;

#[cfg(all(target_feature = "avx512f", target_feature = "avx512vl", target_feature = "avx512bw", target_feature = "vpclmulqdq"))]
mod imp {
    use super::*;
    pub const AVX512: bool = true;
    #[derive(Clone, Copy)]
    #[repr(transparent)]
    pub struct V(pub __m512i);
    impl V {
        #[inline(always)]
        pub fn zero() -> V {
            unsafe { V(_mm512_setzero_si512()) }
        }
        #[inline(always)]
        pub fn splat64(x: u64) -> V {
            unsafe { V(_mm512_set1_epi64(x as i64)) }
        }
        #[inline(always)]
        pub fn splat32(x: u32) -> V {
            unsafe { V(_mm512_set1_epi32(x as i32)) }
        }
        /// The same 128 bits in all four quarters.
        #[inline(always)]
        pub fn splat128(x: X) -> V {
            let x = x.0;
            unsafe { V(_mm512_broadcast_i32x4(x)) }
        }
        /// # Safety
        /// Eight words must be readable at p.
        #[inline(always)]
        pub unsafe fn load(p: *const u64) -> V {
            V(_mm512_loadu_si512(p as _))
        }
        /// The first n words at p, then zeros.
        /// # Safety
        /// min(n, 8) words must be readable at p.
        #[inline(always)]
        pub unsafe fn load_n(p: *const u64, n: usize) -> V {
            V(_mm512_maskz_loadu_epi64(if n >= 8 { 0xff } else { (1u8 << n) - 1 }, p as _))
        }
        /// # Safety
        /// Eight words must be writable at p.
        #[inline(always)]
        pub unsafe fn store(self, p: *mut u64) {
            _mm512_storeu_si512(p as _, self.0)
        }
        #[inline(always)]
        pub fn xor(self, o: V) -> V {
            unsafe { V(_mm512_xor_si512(self.0, o.0)) }
        }
        #[inline(always)]
        pub fn and(self, o: V) -> V {
            unsafe { V(_mm512_and_si512(self.0, o.0)) }
        }
        #[inline(always)]
        pub fn xor3(self, b: V, c: V) -> V {
            unsafe { V(_mm512_ternarylogic_epi64(self.0, b.0, c.0, 0x96)) }
        }
        /// self ^ (b & c)
        #[inline(always)]
        pub fn xor_and(self, b: V, c: V) -> V {
            unsafe { V(_mm512_ternarylogic_epi64(self.0, b.0, c.0, 0x78)) }
        }
        /// The bits of a where self is set, and of b elsewhere.
        #[inline(always)]
        pub fn select(self, a: V, b: V) -> V {
            unsafe { V(_mm512_ternarylogic_epi64(self.0, a.0, b.0, 0xca)) }
        }
        #[inline(always)]
        pub fn shl64<const N: u32>(self) -> V {
            unsafe { V(_mm512_slli_epi64::<N>(self.0)) }
        }
        #[inline(always)]
        pub fn shr64<const N: u32>(self) -> V {
            unsafe { V(_mm512_srli_epi64::<N>(self.0)) }
        }
        #[inline(always)]
        pub fn shl32<const N: u32>(self) -> V {
            unsafe { V(_mm512_slli_epi32::<N>(self.0)) }
        }
        #[inline(always)]
        pub fn add32(self, o: V) -> V {
            unsafe { V(_mm512_add_epi32(self.0, o.0)) }
        }
        #[inline(always)]
        pub fn ror32<const N: i32>(self) -> V {
            unsafe { V(_mm512_ror_epi32::<N>(self.0)) }
        }
        #[inline(always)]
        pub fn add64(self, o: V) -> V {
            unsafe { V(_mm512_add_epi64(self.0, o.0)) }
        }
        #[inline(always)]
        pub fn ror64<const N: i32>(self) -> V {
            unsafe { V(_mm512_ror_epi64::<N>(self.0)) }
        }
        /// Carry-less products of one word of each 128-bit quarter; bit 0 of M picks the word of self, bit 4 that of o.
        #[inline(always)]
        pub fn clmul<const M: i32>(self, o: V) -> V {
            unsafe { V(_mm512_clmulepi64_epi128::<M>(self.0, o.0)) }
        }
        #[inline(always)]
        pub fn unpacklo64(self, o: V) -> V {
            unsafe { V(_mm512_unpacklo_epi64(self.0, o.0)) }
        }
        #[inline(always)]
        pub fn unpackhi64(self, o: V) -> V {
            unsafe { V(_mm512_unpackhi_epi64(self.0, o.0)) }
        }
        /// Keeps the 64-bit lanes whose bit of m is set.
        #[inline(always)]
        pub fn mask64(self, m: u8) -> V {
            unsafe { V(_mm512_maskz_mov_epi64(m, self.0)) }
        }
        /// Lanes N.. of lo, then the first lanes of hi.
        #[inline(always)]
        pub fn align64<const N: i32>(hi: V, lo: V) -> V {
            unsafe { V(_mm512_alignr_epi64::<N>(hi.0, lo.0)) }
        }
        /// Words whose low halves are the lanes of a and high halves those of b: lanes 0 to 7, then 8 to 15.
        #[inline(always)]
        pub fn interleave32(a: V, b: V) -> (V, V) {
            unsafe {
                let i = _mm512_setr_epi32(0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23);
                (
                    V(_mm512_permutex2var_epi32(a.0, i, b.0)),
                    V(_mm512_permutex2var_epi32(a.0, _mm512_add_epi32(i, _mm512_set1_epi32(8)), b.0)),
                )
            }
        }
        /// The inverse of interleave32.
        #[inline(always)]
        pub fn split32(a: V, b: V) -> (V, V) {
            unsafe {
                let i = _mm512_setr_epi32(0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30);
                (
                    V(_mm512_permutex2var_epi32(a.0, i, b.0)),
                    V(_mm512_permutex2var_epi32(a.0, _mm512_add_epi32(i, _mm512_set1_epi32(1)), b.0)),
                )
            }
        }
        /// Eight triples of words, word by word.
        /// # Safety
        /// 24 words must be readable at p.
        #[inline(always)]
        pub unsafe fn load3(p: *const u64) -> [V; 3] {
            let (a, b, c) = (V::load(p).0, V::load(p.add(8)).0, V::load(p.add(16)).0);
            let f = |i, j| V(_mm512_permutex2var_epi64(_mm512_permutex2var_epi64(a, i, b), j, c));
            [
                f(_mm512_setr_epi64(0, 3, 6, 9, 12, 15, 0, 0), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 10, 13)),
                f(_mm512_setr_epi64(1, 4, 7, 10, 13, 0, 0, 0), _mm512_setr_epi64(0, 1, 2, 3, 4, 8, 11, 14)),
                f(_mm512_setr_epi64(2, 5, 8, 11, 14, 0, 0, 0), _mm512_setr_epi64(0, 1, 2, 3, 4, 9, 12, 15)),
            ]
        }
        /// The inverse of load3.
        /// # Safety
        /// 24 words must be writable at p.
        #[inline(always)]
        pub unsafe fn store3([x, y, z]: [V; 3], p: *mut u64) {
            let f = |i, j| V(_mm512_permutex2var_epi64(_mm512_permutex2var_epi64(x.0, i, y.0), j, z.0));
            f(_mm512_setr_epi64(0, 8, 0, 1, 9, 0, 2, 10), _mm512_setr_epi64(0, 1, 8, 3, 4, 9, 6, 7)).store(p);
            f(_mm512_setr_epi64(0, 3, 11, 0, 4, 12, 0, 5), _mm512_setr_epi64(10, 1, 2, 11, 4, 5, 12, 7)).store(p.add(8));
            f(_mm512_setr_epi64(13, 0, 6, 14, 0, 7, 15, 0), _mm512_setr_epi64(0, 13, 2, 3, 14, 5, 6, 15)).store(p.add(16));
        }
        /// Shifts all words by n < 64 places, as products by x^n: the low and the high words.
        #[inline(always)]
        pub fn shift_wide(self, n: u32) -> (V, V) {
            unsafe {
                (
                    V(_mm512_sll_epi64(self.0, _mm_cvtsi32_si128(n as i32))),
                    V(_mm512_srl_epi64(self.0, _mm_cvtsi32_si128(64 - n as i32))),
                )
            }
        }
        /// The XOR of the four quarters.
        #[inline(always)]
        pub fn fold128(self) -> X {
            unsafe {
                let t = _mm256_xor_si256(_mm512_castsi512_si256(self.0), _mm512_extracti64x4_epi64::<1>(self.0));
                X(_mm_xor_si128(_mm256_castsi256_si128(t), _mm256_extracti128_si256::<1>(t)))
            }
        }
        /// Bit i is set if 32-bit lane i of self & m is zero.
        #[inline(always)]
        pub fn zero_lanes32(self, m: V) -> u32 {
            unsafe { _mm512_testn_epi32_mask(self.0, m.0) as u32 }
        }
    }
    #[inline(always)]
    pub(super) fn xor3_128(a: __m128i, b: __m128i, c: __m128i) -> __m128i {
        unsafe { _mm_ternarylogic_epi64(a, b, c, 0x96) }
    }
    #[inline(always)]
    pub(super) fn ror32_128<const N: i32>(a: __m128i) -> __m128i {
        unsafe { _mm_ror_epi32::<N>(a) }
    }
    /// Transposes 16 by 16 lanes of 32 bits.
    #[inline(always)]
    pub fn transpose16(x: &mut [V; 16]) {
        unsafe {
            let mut a = [_mm512_setzero_si512(); 16];
            for i in 0..8 {
                let (p, q) = (x[2 * i].0, x[2 * i + 1].0);
                a[2 * i] = _mm512_unpacklo_epi32(p, q);
                a[2 * i + 1] = _mm512_unpackhi_epi32(p, q);
            }
            let mut b = a;
            for o in [0, 4, 8, 12] {
                b[o] = _mm512_unpacklo_epi64(a[o], a[o + 2]);
                b[o + 1] = _mm512_unpackhi_epi64(a[o], a[o + 2]);
                b[o + 2] = _mm512_unpacklo_epi64(a[o + 1], a[o + 3]);
                b[o + 3] = _mm512_unpackhi_epi64(a[o + 1], a[o + 3]);
            }
            for i in 0..4 {
                let l0 = _mm512_shuffle_i32x4(b[i], b[4 + i], 0x88);
                let h0 = _mm512_shuffle_i32x4(b[i], b[4 + i], 0xdd);
                let l1 = _mm512_shuffle_i32x4(b[8 + i], b[12 + i], 0x88);
                let h1 = _mm512_shuffle_i32x4(b[8 + i], b[12 + i], 0xdd);
                x[i].0 = _mm512_shuffle_i32x4(l0, l1, 0x88);
                x[8 + i].0 = _mm512_shuffle_i32x4(l0, l1, 0xdd);
                x[4 + i].0 = _mm512_shuffle_i32x4(h0, h1, 0x88);
                x[12 + i].0 = _mm512_shuffle_i32x4(h0, h1, 0xdd);
            }
        }
    }
}

#[cfg(not(all(
    target_feature = "avx512f",
    target_feature = "avx512vl",
    target_feature = "avx512bw",
    target_feature = "vpclmulqdq"
)))]
mod imp {
    use super::*;
    #[cfg(not(all(target_feature = "avx2", target_feature = "pclmulqdq")))]
    compile_error!("build with RUSTFLAGS=\"-C target-cpu=native\", or with at least +avx2,+pclmulqdq");
    pub const AVX512: bool = false;
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct V(pub __m256i, pub __m256i);
    macro_rules! two {
        ($f:ident, $a:expr, $b:expr) => {
            unsafe { V($f($a.0, $b.0), $f($a.1, $b.1)) }
        };
    }
    #[cfg(target_feature = "vpclmulqdq")]
    #[inline(always)]
    unsafe fn cl<const M: i32>(a: __m256i, b: __m256i) -> __m256i {
        _mm256_clmulepi64_epi128::<M>(a, b)
    }
    #[cfg(not(target_feature = "vpclmulqdq"))]
    #[inline(always)]
    unsafe fn cl<const M: i32>(a: __m256i, b: __m256i) -> __m256i {
        let lo = _mm_clmulepi64_si128::<M>(_mm256_castsi256_si128(a), _mm256_castsi256_si128(b));
        let hi = _mm_clmulepi64_si128::<M>(_mm256_extracti128_si256::<1>(a), _mm256_extracti128_si256::<1>(b));
        _mm256_set_m128i(hi, lo)
    }
    /// Rotation of 32-bit lanes; by whole bytes it is one shuffle.
    #[inline(always)]
    pub unsafe fn ror256<const N: i32>(a: __m256i) -> __m256i {
        match N {
            16 => _mm256_shuffle_epi8(
                a,
                _mm256_set_epi64x(0x0d0c0f0e09080b0a, 0x0504070601000302, 0x0d0c0f0e09080b0a, 0x0504070601000302),
            ),
            8 => _mm256_shuffle_epi8(
                a,
                _mm256_set_epi64x(0x0c0f0e0d080b0a09, 0x0407060500030201, 0x0c0f0e0d080b0a09, 0x0407060500030201),
            ),
            _ => _mm256_or_si256(_mm256_srli_epi32::<N>(a), _mm256_sll_epi32(a, _mm_cvtsi32_si128(32 - N))),
        }
    }
    impl V {
        #[inline(always)]
        pub fn zero() -> V {
            unsafe { V(_mm256_setzero_si256(), _mm256_setzero_si256()) }
        }
        #[inline(always)]
        pub fn splat64(x: u64) -> V {
            let a = unsafe { _mm256_set1_epi64x(x as i64) };
            V(a, a)
        }
        #[inline(always)]
        pub fn splat32(x: u32) -> V {
            let a = unsafe { _mm256_set1_epi32(x as i32) };
            V(a, a)
        }
        #[inline(always)]
        pub fn splat128(x: X) -> V {
            let x = x.0;
            let a = unsafe { _mm256_broadcastsi128_si256(x) };
            V(a, a)
        }
        /// # Safety
        /// Eight words must be readable at p.
        #[inline(always)]
        pub unsafe fn load(p: *const u64) -> V {
            V(_mm256_loadu_si256(p as _), _mm256_loadu_si256(p.add(4) as _))
        }
        /// # Safety
        /// min(n, 8) words must be readable at p.
        #[inline(always)]
        pub unsafe fn load_n(p: *const u64, n: usize) -> V {
            if n >= 8 {
                return V::load(p);
            }
            let mut t = [0u64; 8];
            std::ptr::copy_nonoverlapping(p, t.as_mut_ptr(), n);
            V::load(t.as_ptr())
        }
        /// # Safety
        /// Eight words must be writable at p.
        #[inline(always)]
        pub unsafe fn store(self, p: *mut u64) {
            _mm256_storeu_si256(p as _, self.0);
            _mm256_storeu_si256(p.add(4) as _, self.1)
        }
        #[inline(always)]
        pub fn xor(self, o: V) -> V {
            two!(_mm256_xor_si256, self, o)
        }
        #[inline(always)]
        pub fn and(self, o: V) -> V {
            two!(_mm256_and_si256, self, o)
        }
        #[inline(always)]
        pub fn xor3(self, b: V, c: V) -> V {
            self.xor(b).xor(c)
        }
        #[inline(always)]
        pub fn xor_and(self, b: V, c: V) -> V {
            self.xor(b.and(c))
        }
        #[inline(always)]
        pub fn select(self, a: V, b: V) -> V {
            b.xor(self.and(a.xor(b)))
        }
        #[inline(always)]
        pub fn shl64<const N: u32>(self) -> V {
            unsafe {
                let n = _mm_cvtsi32_si128(N as i32);
                V(_mm256_sll_epi64(self.0, n), _mm256_sll_epi64(self.1, n))
            }
        }
        #[inline(always)]
        pub fn shr64<const N: u32>(self) -> V {
            unsafe {
                let n = _mm_cvtsi32_si128(N as i32);
                V(_mm256_srl_epi64(self.0, n), _mm256_srl_epi64(self.1, n))
            }
        }
        #[inline(always)]
        pub fn shl32<const N: u32>(self) -> V {
            unsafe {
                let n = _mm_cvtsi32_si128(N as i32);
                V(_mm256_sll_epi32(self.0, n), _mm256_sll_epi32(self.1, n))
            }
        }
        #[inline(always)]
        pub fn add32(self, o: V) -> V {
            two!(_mm256_add_epi32, self, o)
        }
        #[inline(always)]
        pub fn add64(self, o: V) -> V {
            two!(_mm256_add_epi64, self, o)
        }
        #[inline(always)]
        pub fn ror64<const N: i32>(self) -> V {
            unsafe {
                let f = |a| _mm256_or_si256(_mm256_srli_epi64::<N>(a), _mm256_sll_epi64(a, _mm_cvtsi32_si128(64 - N)));
                V(f(self.0), f(self.1))
            }
        }
        #[inline(always)]
        pub fn ror32<const N: i32>(self) -> V {
            unsafe { V(ror256::<N>(self.0), ror256::<N>(self.1)) }
        }
        #[inline(always)]
        pub fn clmul<const M: i32>(self, o: V) -> V {
            unsafe { V(cl::<M>(self.0, o.0), cl::<M>(self.1, o.1)) }
        }
        #[inline(always)]
        pub fn unpacklo64(self, o: V) -> V {
            two!(_mm256_unpacklo_epi64, self, o)
        }
        #[inline(always)]
        pub fn unpackhi64(self, o: V) -> V {
            two!(_mm256_unpackhi_epi64, self, o)
        }
        #[inline(always)]
        pub fn mask64(self, m: u8) -> V {
            let k: [u64; 8] = std::array::from_fn(|i| 0u64.wrapping_sub((m >> i & 1) as u64));
            self.and(V::from_words(k))
        }
        #[inline(always)]
        pub fn align64<const N: i32>(hi: V, lo: V) -> V {
            let t = [lo.words(), hi.words()];
            unsafe { V::load((t.as_ptr() as *const u64).add(N as usize)) }
        }
        #[inline(always)]
        pub fn interleave32(a: V, b: V) -> (V, V) {
            unsafe {
                let f = |a, b| {
                    let (l, h) = (_mm256_unpacklo_epi32(a, b), _mm256_unpackhi_epi32(a, b));
                    V(_mm256_permute2x128_si256::<0x20>(l, h), _mm256_permute2x128_si256::<0x31>(l, h))
                };
                (f(a.0, b.0), f(a.1, b.1))
            }
        }
        #[inline(always)]
        pub fn split32(a: V, b: V) -> (V, V) {
            unsafe {
                let f = |a: V| {
                    let (x, y) = (_mm256_castsi256_ps(a.0), _mm256_castsi256_ps(a.1));
                    let g = |v| _mm256_permute4x64_epi64::<0xd8>(_mm256_castps_si256(v));
                    (g(_mm256_shuffle_ps::<0x88>(x, y)), g(_mm256_shuffle_ps::<0xdd>(x, y)))
                };
                let (p, q) = (f(a), f(b));
                (V(p.0, q.0), V(p.1, q.1))
            }
        }
        /// # Safety
        /// 24 words must be readable at p.
        #[inline(always)]
        pub unsafe fn load3(p: *const u64) -> [V; 3] {
            std::array::from_fn(|l| V::from_words(std::array::from_fn(|i| *p.add(3 * i + l))))
        }
        /// # Safety
        /// 24 words must be writable at p.
        #[inline(always)]
        pub unsafe fn store3(v: [V; 3], p: *mut u64) {
            let w = v.map(V::words);
            for i in 0..24 {
                *p.add(i) = w[i % 3][i / 3];
            }
        }
        #[inline(always)]
        pub fn shift_wide(self, n: u32) -> (V, V) {
            unsafe {
                let (l, h) = (_mm_cvtsi32_si128(n as i32), _mm_cvtsi32_si128(64 - n as i32));
                (
                    V(_mm256_sll_epi64(self.0, l), _mm256_sll_epi64(self.1, l)),
                    V(_mm256_srl_epi64(self.0, h), _mm256_srl_epi64(self.1, h)),
                )
            }
        }
        #[inline(always)]
        pub fn fold128(self) -> X {
            unsafe {
                let t = _mm256_xor_si256(self.0, self.1);
                X(_mm_xor_si128(_mm256_castsi256_si128(t), _mm256_extracti128_si256::<1>(t)))
            }
        }
        #[inline(always)]
        pub fn zero_lanes32(self, m: V) -> u32 {
            unsafe {
                let t = self.and(m);
                let f = |a| _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(a, _mm256_setzero_si256()))) as u32;
                f(t.0) | f(t.1) << 8
            }
        }
    }
    #[inline(always)]
    pub(super) fn xor3_128(a: __m128i, b: __m128i, c: __m128i) -> __m128i {
        unsafe { _mm_xor_si128(_mm_xor_si128(a, b), c) }
    }
    #[inline(always)]
    pub(super) fn ror32_128<const N: i32>(a: __m128i) -> __m128i {
        unsafe { _mm_or_si128(_mm_srli_epi32::<N>(a), _mm_sll_epi32(a, _mm_cvtsi32_si128(32 - N))) }
    }
    #[inline(always)]
    unsafe fn transpose8(x: [__m256i; 8]) -> [__m256i; 8] {
        let a: [__m256i; 8] = std::array::from_fn(|i| {
            let (p, q) = (x[i & !1], x[i | 1]);
            if i & 1 == 0 {
                _mm256_unpacklo_epi32(p, q)
            } else {
                _mm256_unpackhi_epi32(p, q)
            }
        });
        let b: [__m256i; 8] = std::array::from_fn(|i| {
            let (p, q) = (a[(i & 4) + (i >> 1 & 1)], a[(i & 4) + (i >> 1 & 1) + 2]);
            if i & 1 == 0 {
                _mm256_unpacklo_epi64(p, q)
            } else {
                _mm256_unpackhi_epi64(p, q)
            }
        });
        std::array::from_fn(|i| {
            let (p, q) = (b[i & 3], b[4 + (i & 3)]);
            if i < 4 {
                _mm256_permute2x128_si256::<0x20>(p, q)
            } else {
                _mm256_permute2x128_si256::<0x31>(p, q)
            }
        })
    }
    #[inline(always)]
    pub fn transpose16(x: &mut [V; 16]) {
        unsafe {
            let a = transpose8(std::array::from_fn(|i| x[i].0));
            let b = transpose8(std::array::from_fn(|i| x[i].1));
            let c = transpose8(std::array::from_fn(|i| x[8 + i].0));
            let d = transpose8(std::array::from_fn(|i| x[8 + i].1));
            for i in 0..8 {
                x[i] = V(a[i], c[i]);
                x[8 + i] = V(b[i], d[i]);
            }
        }
    }
}
pub use imp::*;

/// Are the GFNI and VBMI instructions there? Kernels that need them have a second form without.
pub const GFNI: bool = AVX512 && cfg!(all(target_feature = "gfni", target_feature = "avx512vbmi"));
#[cfg(all(
    target_feature = "avx512f",
    target_feature = "avx512vl",
    target_feature = "avx512bw",
    target_feature = "vpclmulqdq",
    target_feature = "gfni",
    target_feature = "avx512vbmi"
))]
impl V {
    /// Applies to each byte the 8 by 8 bit matrix in the word of m at the same lane.
    #[inline(always)]
    pub fn affine(self, m: V) -> V {
        unsafe { V(_mm512_gf2p8affine_epi64_epi8::<0>(self.0, m.0)) }
    }
    /// Byte i of the result is byte ix[i] of self.
    #[inline(always)]
    pub fn permute8(self, ix: V) -> V {
        unsafe { V(_mm512_permutexvar_epi8(ix.0, self.0)) }
    }
}
#[cfg(not(all(
    target_feature = "avx512f",
    target_feature = "avx512vl",
    target_feature = "avx512bw",
    target_feature = "vpclmulqdq",
    target_feature = "gfni",
    target_feature = "avx512vbmi"
)))]
impl V {
    pub fn affine(self, m: V) -> V {
        let (x, m) = (self.bytes(), m.bytes());
        V::from_bytes(std::array::from_fn(|i| {
            (0..8).fold(0, |s, b| s | ((m[i / 8 * 8 + 7 - b] & x[i]).count_ones() as u8 & 1) << b)
        }))
    }
    pub fn permute8(self, ix: V) -> V {
        let x = self.bytes();
        V::from_bytes(ix.bytes().map(|i| x[i as usize & 63]))
    }
}

/// A vector of 128 bits: two words, or four 32-bit lanes.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct X(pub __m128i);
impl X {
    #[inline(always)]
    pub fn zero() -> X {
        unsafe { X(_mm_setzero_si128()) }
    }
    #[inline(always)]
    pub fn new(lo: u64, hi: u64) -> X {
        unsafe { X(_mm_set_epi64x(hi as i64, lo as i64)) }
    }
    /// The word x, and zero above it.
    #[inline(always)]
    pub fn word(x: u64) -> X {
        unsafe { X(_mm_cvtsi64_si128(x as i64)) }
    }
    #[inline(always)]
    pub fn splat(x: u64) -> X {
        unsafe { X(_mm_set1_epi64x(x as i64)) }
    }
    /// Words 0 and 1 of w.
    #[inline(always)]
    pub fn load(w: &[u64]) -> X {
        assert!(w.len() >= 2);
        unsafe { X(_mm_loadu_si128(w.as_ptr() as _)) }
    }
    #[inline(always)]
    pub fn words(self) -> [u64; 2] {
        unsafe { std::mem::transmute(self) }
    }
    #[inline(always)]
    pub fn lo(self) -> u64 {
        unsafe { _mm_cvtsi128_si64(self.0) as u64 }
    }
    #[inline(always)]
    pub fn xor(self, o: X) -> X {
        unsafe { X(_mm_xor_si128(self.0, o.0)) }
    }
    #[inline(always)]
    pub fn xor3(self, b: X, c: X) -> X {
        X(xor3_128(self.0, b.0, c.0))
    }
    #[inline(always)]
    pub fn shl64<const N: i32>(self) -> X {
        unsafe { X(_mm_slli_epi64::<N>(self.0)) }
    }
    #[inline(always)]
    pub fn shr64<const N: i32>(self) -> X {
        unsafe { X(_mm_srli_epi64::<N>(self.0)) }
    }
    /// Carry-less product; bit 0 of M picks the word of self, bit 4 that of o.
    #[inline(always)]
    pub fn clmul<const M: i32>(self, o: X) -> X {
        unsafe { X(_mm_clmulepi64_si128::<M>(self.0, o.0)) }
    }
    #[inline(always)]
    pub fn unpacklo64(self, o: X) -> X {
        unsafe { X(_mm_unpacklo_epi64(self.0, o.0)) }
    }
    #[inline(always)]
    pub fn unpackhi64(self, o: X) -> X {
        unsafe { X(_mm_unpackhi_epi64(self.0, o.0)) }
    }
    #[inline(always)]
    pub fn from_halves(w: [u32; 4]) -> X {
        unsafe { std::mem::transmute(w) }
    }
    #[inline(always)]
    pub fn add32(self, o: X) -> X {
        unsafe { X(_mm_add_epi32(self.0, o.0)) }
    }
    #[inline(always)]
    pub fn ror32<const N: i32>(self) -> X {
        X(ror32_128::<N>(self.0))
    }
    /// Lane i of the result is lane (M >> 2 i) & 3.
    #[inline(always)]
    pub fn shuffle32<const M: i32>(self) -> X {
        unsafe { X(_mm_shuffle_epi32::<M>(self.0)) }
    }
}
/// The XOR of t[256 i + byte i of w] over i < 8.
#[inline(always)]
pub fn xor_rows(t: &[[u64; 4]; 2048], w: u64) -> [u64; 4] {
    unsafe {
        let l = |i: usize| _mm256_loadu_si256(t.as_ptr().add(i * 256 + ((w >> (8 * i)) & 255) as usize) as *const __m256i);
        let x = |a, b| _mm256_xor_si256(a, b);
        std::mem::transmute(x(x(x(l(0), l(1)), x(l(2), l(3))), x(x(l(4), l(5)), x(l(6), l(7)))))
    }
}
#[inline(always)]
pub fn prefetch<T>(p: *const T) {
    unsafe { _mm_prefetch::<_MM_HINT_T0>(p as _) }
}
