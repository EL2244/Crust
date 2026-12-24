//! Products in GF(2^256) = GF(2)[x] / (x^256 + x^10 + x^5 + x^2 + 1), on four words with the low one first. The default
//! build multiplies in software. With the feature instruction it takes PCLMULQDQ where the processor has it, and on
//! lists its form on 512 bits. No form branches on or indexes by its inputs.
#![cfg_attr(not(feature = "instruction"), forbid(unsafe_code))]

/// A polynomial of 256 bits.
pub type Words = [u64; 4];

/// Runs the form with the instruction if it exists, and else the form in software.
macro_rules! either {
    ($call:ident($($argument:expr),*)) => {{
        #[cfg(all(feature = "instruction", target_arch = "x86_64"))]
        if std::arch::is_x86_feature_detected!("pclmulqdq") {
            return hard::$call($($argument),*);
        }
        soft::$call($($argument),*)
    }};
}

/// The same for calls on lists, which take four products at a time where the processor has the wide instruction.
macro_rules! widest {
    ($len:expr, $call:ident($($argument:expr),*)) => {{
        #[cfg(all(feature = "instruction", target_arch = "x86_64"))]
        if $len >= 16 && wide::found() {
            return wide::$call($($argument),*);
        }
        either!($call($($argument),*))
    }};
}

/// An element of a list.
pub trait Element: AsRef<Words> + AsMut<Words> {}

impl<T: AsRef<Words> + AsMut<Words>> Element for T {}

#[derive(Clone, Copy)]
struct Plain(Words);

impl AsRef<Words> for Plain {
    #[inline(always)]
    fn as_ref(&self) -> &Words {
        &self.0
    }
}

/// out[i] = a[i] b[i] in the field. It panics unless the lists have one length, as the next three calls do.
#[inline(always)]
pub fn times_into<T: Element>(out: &mut [T], a: &[T], b: &[T]) {
    assert!(out.len() == a.len() && out.len() == b.len());
    widest!(out.len(), times_into(out, a, b))
}

/// out[i] = out[i] b[i].
#[inline(always)]
pub fn times_each<T: Element>(out: &mut [T], b: &[T]) {
    assert!(out.len() == b.len());
    widest!(out.len(), times_each(out, b))
}

/// out[i] = a[i]^2.
#[inline(always)]
pub fn square_into<T: Element>(out: &mut [T], a: &[T]) {
    assert!(out.len() == a.len());
    widest!(out.len(), square_into(out, a))
}

/// out[i] = out[i] + s d[i].
#[inline(always)]
pub fn scale_add<T: Element>(out: &mut [T], d: &[T], s: &Words) {
    assert!(out.len() == d.len());
    widest!(out.len(), scale_add(out, d, s))
}

/// v[i] = the sum over m of w[m] v[m size + i], for i under count. It takes one to eight weights, and count up to size.
#[inline(always)]
pub fn mix<T: Element>(v: &mut [T], w: &[T], size: usize, count: usize) {
    assert!(!w.is_empty() && w.len() <= 8 && count <= size && (w.len() - 1) * size + count <= v.len());
    widest!(4 * count, mix(v, w, size, count))
}

/// The calls on lists, from times, square and inner.
macro_rules! lists {
    () => {
        /// See the call of the crate.
        #[inline(always)]
        pub fn times_into<T: Element>(out: &mut [T], a: &[T], b: &[T]) {
            for i in 0..out.len() {
                *out[i].as_mut() = times(a[i].as_ref(), b[i].as_ref());
            }
        }

        /// See the call of the crate.
        #[inline(always)]
        pub fn times_each<T: Element>(out: &mut [T], b: &[T]) {
            for i in 0..out.len() {
                *out[i].as_mut() = times(out[i].as_ref(), b[i].as_ref());
            }
        }

        /// See the call of the crate.
        #[inline(always)]
        pub fn square_into<T: Element>(out: &mut [T], a: &[T]) {
            for i in 0..out.len() {
                *out[i].as_mut() = square(a[i].as_ref());
            }
        }

        /// See the call of the crate.
        #[inline(always)]
        pub fn scale_add<T: Element>(out: &mut [T], d: &[T], s: &Words) {
            for i in 0..out.len() {
                let (p, x) = (times(d[i].as_ref(), s), out[i].as_mut());
                *x = [x[0] ^ p[0], x[1] ^ p[1], x[2] ^ p[2], x[3] ^ p[3]];
            }
        }

        /// See the call of the crate.
        #[inline(always)]
        pub fn mix<T: Element>(v: &mut [T], w: &[T], size: usize, count: usize) {
            let (mut weights, mut column) = ([Plain([0; 4]); 8], [Plain([0; 4]); 8]);
            for m in 0..w.len() {
                weights[m].0 = *w[m].as_ref();
            }
            for i in 0..count {
                for m in 0..w.len() {
                    column[m].0 = *v[m * size + i].as_ref();
                }
                *v[i].as_mut() = inner(&weights[..w.len()], &column[..w.len()]);
            }
        }
    };
}

/// The product of polynomials, in eight words.
#[inline(always)]
pub fn product(a: &Words, b: &Words) -> [u64; 8] {
    either!(product(a, b))
}

/// The sum of the products a[i] b[i] of polynomials. It panics unless the lists have one length, as inner does.
#[inline(always)]
pub fn dot<T: AsRef<Words>>(a: &[T], b: &[T]) -> [u64; 8] {
    assert!(a.len() == b.len());
    widest!(a.len(), dot(a, b))
}

/// The same sum in the field.
#[inline(always)]
pub fn inner<T: AsRef<Words>>(a: &[T], b: &[T]) -> Words {
    assert!(a.len() == b.len());
    widest!(a.len(), inner(a, b))
}

/// The product in the field.
#[inline(always)]
pub fn times(a: &Words, b: &Words) -> Words {
    either!(times(a, b))
}

/// The square in the field.
#[inline(always)]
pub fn square(a: &Words) -> Words {
    either!(square(a))
}

/// The element of the field that a polynomial of 512 bits stands for. Word 4 first takes what the top word carries.
#[inline(always)]
pub fn reduce(p: &[u64; 8]) -> Words {
    let high = [p[4] ^ (p[7] >> 62) ^ (p[7] >> 59) ^ (p[7] >> 54), p[5], p[6], p[7]];
    let (mut out, mut carry) = ([0u64; 4], [0u64; 4]);
    for i in 0..4 {
        let t = high[i];
        out[i] = p[i] ^ t ^ (t << 2) ^ (t << 5) ^ (t << 10);
        carry[i] = (t >> 62) ^ (t >> 59) ^ (t >> 54);
    }
    [out[0], out[1] ^ carry[0], out[2] ^ carry[1], out[3] ^ carry[2]]
}

/// The forms in software, which leave the test of lengths to the calls above.
pub mod soft {
    use super::Element;
    use super::Plain;
    use super::Words;
    use super::reduce;

    lists!();

    const M: u64 = 0x1111_1111_1111_1111;

    /// The product of two words, by integer products with gaps of three bits. The low four bits of a are taken apart,
    /// so that no column sums sixteen terms. Their products with a part of b have one term in a column.
    #[inline(always)]
    fn word(a: u64, b: u64) -> (u64, u64) {
        let (mut x, mut y) = ([0u128; 4], [0u128; 8]);
        for i in 0..4 {
            x[i] = (a & (M << i) & !15) as u128;
            y[i] = (b & (M << i)) as u128;
            y[i + 4] = y[i];
        }
        let (mut low, mut high) = (0u64, 0u64);
        for r in 0..4 {
            let mut sum = 0u128;
            for i in 0..4 {
                sum ^= x[i].wrapping_mul(y[r + 4 - i]);
            }
            low |= sum as u64 & (M << r);
            high |= (sum >> 64) as u64 & (M << r);
        }
        for i in 0..4 {
            let part = ((a & 15) as u128).wrapping_mul(y[i]);
            low ^= part as u64;
            high ^= (part >> 64) as u64;
        }
        (low, high)
    }

    #[inline(always)]
    fn two(a0: u64, a1: u64, b0: u64, b1: u64) -> [u64; 4] {
        let (low, high, middle) = (word(a0, b0), word(a1, b1), word(a0 ^ a1, b0 ^ b1));
        let (m0, m1) = (middle.0 ^ low.0 ^ high.0, middle.1 ^ low.1 ^ high.1);
        [low.0, low.1 ^ m0, high.0 ^ m1, high.1]
    }

    /// The product of polynomials, by Karatsuba's three products at two levels.
    #[inline(never)]
    pub fn product(a: &Words, b: &Words) -> [u64; 8] {
        let (low, high) = (two(a[0], a[1], b[0], b[1]), two(a[2], a[3], b[2], b[3]));
        let middle = two(a[0] ^ a[2], a[1] ^ a[3], b[0] ^ b[2], b[1] ^ b[3]);
        let mut out = [0u64; 8];
        for i in 0..4 {
            out[i] ^= low[i];
            out[i + 2] ^= middle[i] ^ low[i] ^ high[i];
            out[i + 4] ^= high[i];
        }
        out
    }

    /// The sum of products.
    #[inline(never)]
    pub fn dot<T: AsRef<Words>>(a: &[T], b: &[T]) -> [u64; 8] {
        let mut out = [0u64; 8];
        for i in 0..if a.len() < b.len() { a.len() } else { b.len() } {
            let p = product(a[i].as_ref(), b[i].as_ref());
            for w in 0..8 {
                out[w] ^= p[w];
            }
        }
        out
    }

    /// The sum of products in the field.
    #[inline(never)]
    pub fn inner<T: AsRef<Words>>(a: &[T], b: &[T]) -> Words {
        reduce(&dot(a, b))
    }

    /// The product in the field.
    #[inline(never)]
    pub fn times(a: &Words, b: &Words) -> Words {
        reduce(&product(a, b))
    }

    /// The square in the field: a zero goes between any two bits.
    #[inline(never)]
    pub fn square(a: &Words) -> Words {
        let mut out = [0u64; 8];
        for i in 0..8 {
            let mut x = (a[i / 2] >> (32 * (i % 2))) & 0xffff_ffff;
            x = (x | x << 16) & 0x0000_ffff_0000_ffff;
            x = (x | x << 8) & 0x00ff_00ff_00ff_00ff;
            x = (x | x << 4) & 0x0f0f_0f0f_0f0f_0f0f;
            x = (x | x << 2) & 0x3333_3333_3333_3333;
            out[i] = (x | x << 1) & 0x5555_5555_5555_5555;
        }
        reduce(&out)
    }
}

#[cfg(all(feature = "instruction", target_arch = "x86_64"))]
#[allow(unsafe_code)]
mod hard {
    use super::Element;
    use super::Plain;
    use super::Words;
    use core::arch::asm;
    use core::arch::x86_64::*;

    lists!();

    /// Two words.
    #[derive(Clone, Copy)]
    struct V(__m128i);

    // SAFETY, for all calls but word: SSE2 is part of x86-64.
    impl V {
        #[inline(always)]
        fn new(low: u64, high: u64) -> V {
            unsafe { V(_mm_set_epi64x(high as i64, low as i64)) }
        }

        #[inline(always)]
        fn xor(self, b: V) -> V {
            unsafe { V(_mm_xor_si128(self.0, b.0)) }
        }

        /// The low word, moved up.
        #[inline(always)]
        fn up(self) -> V {
            unsafe { V(_mm_slli_si128::<8>(self.0)) }
        }

        /// The high word, moved down.
        #[inline(always)]
        fn down(self) -> V {
            unsafe { V(_mm_srli_si128::<8>(self.0)) }
        }

        /// The high word of self below the low word of b.
        #[inline(always)]
        fn across(self, b: V) -> V {
            unsafe {
                V(_mm_castpd_si128(_mm_shuffle_pd::<1>(_mm_castsi128_pd(self.0), _mm_castsi128_pd(b.0))))
            }
        }

        #[cfg(not(target_feature = "avx2"))]
        /// Each word times x^10 + x^5 + x^2 + 1, cut to a word.
        #[inline(always)]
        fn spread(self) -> V {
            unsafe {
                let (a, b) = (_mm_slli_epi64::<2>(self.0), _mm_slli_epi64::<5>(self.0));
                self.xor(V(a)).xor(V(b).xor(V(_mm_slli_epi64::<10>(self.0))))
            }
        }

        #[cfg(not(target_feature = "avx2"))]
        /// What spread cuts off.
        #[inline(always)]
        fn carry(self) -> V {
            unsafe {
                let (a, b) = (_mm_srli_epi64::<62>(self.0), _mm_srli_epi64::<59>(self.0));
                V(a).xor(V(b)).xor(V(_mm_srli_epi64::<54>(self.0)))
            }
        }

        /// Word I & 1 of self times word I >> 4 of b.
        #[inline(always)]
        fn word<const I: u8>(self, b: V) -> V {
            let mut r = self.0;
            // SAFETY: the instruction reads and writes registers alone, and this module runs only where it exists.
            #[cfg(target_feature = "avx")]
            unsafe {
                asm!("vpclmulqdq {r}, {a}, {b}, {i}", r = lateout(xmm_reg) r, a = in(xmm_reg) r, b = in(xmm_reg) b.0, i = const I, options(pure, nomem, nostack, preserves_flags))
            }
            // SAFETY: as above.
            #[cfg(not(target_feature = "avx"))]
            unsafe {
                asm!("pclmulqdq {r}, {b}, {i}", r = inout(xmm_reg) r, b = in(xmm_reg) b.0, i = const I, options(pure, nomem, nostack, preserves_flags))
            }
            V(r)
        }
    }

    #[inline(always)]
    fn halves(a: &Words) -> (V, V) {
        (V::new(a[0], a[1]), V::new(a[2], a[3]))
    }

    /// The low, middle and high parts of a product of two words by two words.
    #[inline(always)]
    fn two(a: V, b: V) -> [V; 3] {
        [a.word::<0x00>(b), a.word::<0x01>(b).xor(a.word::<0x10>(b)), a.word::<0x11>(b)]
    }

    /// The parts of Karatsuba's three products.
    #[inline(always)]
    fn parts(a: &Words, b: &Words) -> [[V; 3]; 3] {
        let ((a0, a1), (b0, b1)) = (halves(a), halves(b));
        [two(a0, b0), two(a0.xor(a1), b0.xor(b1)), two(a1, b1)]
    }

    /// The polynomial that parts, or sums of parts, stand for.
    #[inline(always)]
    fn join(p: &[[V; 3]; 3]) -> [V; 4] {
        let [low, middle, high] = *p;
        let (m0, m2) = (middle[0].xor(low[0]).xor(high[0]), middle[2].xor(low[2]).xor(high[2]));
        let m1 = middle[1].xor(low[1]).xor(high[1]);
        [
            low[0].xor(low[1].up()),
            low[2].xor(m0).xor(low[1].across(m1)),
            high[0].xor(m2).xor(m1.across(high[1])),
            high[2].xor(high[1].down()),
        ]
    }

    /// The same steps on four words at once. The carry of the top word comes round to word 0 of the high half.
    #[cfg(target_feature = "avx2")]
    #[inline(always)]
    fn reduce(p: [V; 4]) -> Words {
        // SAFETY: the build has AVX2, and one vector has the size of four words.
        unsafe {
            let (low, high) = (_mm256_set_m128i(p[1].0, p[0].0), _mm256_set_m128i(p[3].0, p[2].0));
            let carry = _mm256_xor_si256(_mm256_srli_epi64::<62>(high), _mm256_srli_epi64::<59>(high));
            let carry = _mm256_xor_si256(carry, _mm256_srli_epi64::<54>(high));
            let (carry, zero) = (_mm256_permute4x64_epi64::<0x93>(carry), _mm256_setzero_si256());
            let high = _mm256_xor_si256(high, _mm256_blend_epi32::<0x03>(zero, carry));
            let low = _mm256_xor_si256(low, _mm256_blend_epi32::<0xfc>(zero, carry));
            let a = _mm256_xor_si256(_mm256_slli_epi64::<2>(high), _mm256_slli_epi64::<5>(high));
            let b = _mm256_xor_si256(_mm256_slli_epi64::<10>(high), high);
            core::mem::transmute::<__m256i, Words>(_mm256_xor_si256(low, _mm256_xor_si256(a, b)))
        }
    }

    #[cfg(not(target_feature = "avx2"))]
    #[inline(always)]
    fn reduce(p: [V; 4]) -> Words {
        let top = p[3].carry();
        let low = p[2].xor(top.down());
        let carry = low.carry();
        let out = [p[0].xor(low.spread()).xor(carry.up()), p[1].xor(p[3].spread()).xor(carry.across(top))];
        four(out[0], out[1])
    }

    /// A build with wider vectors reads the words back in one piece, so it writes them in one piece.
    #[inline(always)]
    fn four(low: V, high: V) -> Words {
        // SAFETY: the build has AVX, and one vector has the size of four words.
        #[cfg(target_feature = "avx")]
        let out = unsafe { core::mem::transmute::<__m256i, Words>(_mm256_set_m128i(high.0, low.0)) };
        // SAFETY: two vectors have the size of four words.
        #[cfg(not(target_feature = "avx"))]
        let out = unsafe { core::mem::transmute::<[__m128i; 2], Words>([low.0, high.0]) };
        out
    }

    #[inline(always)]
    fn words(p: [V; 4]) -> [u64; 8] {
        let (a, b) = (four(p[0], p[1]), four(p[2], p[3]));
        [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]
    }

    #[inline(always)]
    pub fn product(a: &Words, b: &Words) -> [u64; 8] {
        words(join(&parts(a, b)))
    }

    #[inline(always)]
    pub fn dot<T: AsRef<Words>>(a: &[T], b: &[T]) -> [u64; 8] {
        words(sum(a, b))
    }

    #[inline(always)]
    pub fn inner<T: AsRef<Words>>(a: &[T], b: &[T]) -> Words {
        reduce(sum(a, b))
    }

    #[inline(always)]
    fn sum<T: AsRef<Words>>(a: &[T], b: &[T]) -> [V; 4] {
        let mut sum = [[V::new(0, 0); 3]; 3];
        for i in 0..if a.len() < b.len() { a.len() } else { b.len() } {
            let p = parts(a[i].as_ref(), b[i].as_ref());
            for k in 0..3 {
                sum[k] = [sum[k][0].xor(p[k][0]), sum[k][1].xor(p[k][1]), sum[k][2].xor(p[k][2])];
            }
        }
        join(&sum)
    }

    #[inline(always)]
    pub fn times(a: &Words, b: &Words) -> Words {
        reduce(join(&parts(a, b)))
    }

    #[inline(always)]
    pub fn square(a: &Words) -> Words {
        let (a0, a1) = halves(a);
        reduce([a0.word::<0x00>(a0), a0.word::<0x11>(a0), a1.word::<0x00>(a1), a1.word::<0x11>(a1)])
    }
}

/// Four products side by side, on vectors that hold the same half of four elements.
#[cfg(all(feature = "instruction", target_arch = "x86_64"))]
#[allow(unsafe_code)]
mod wide {
    use super::Element;
    use super::Words;
    use super::hard;
    use core::arch::x86_64::*;
    use std::arch::is_x86_feature_detected as has;

    /// Whether the processor has what this module needs.
    #[inline(always)]
    pub fn found() -> bool {
        has!("vpclmulqdq") && has!("avx512f") && has!("avx512bw") && has!("pclmulqdq")
    }

    type W = __m512i;

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn three(a: W, b: W, c: W) -> W {
        _mm512_ternarylogic_epi64::<0x96>(a, b, c)
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn pair(a: &Words, b: &Words) -> W {
        // SAFETY: each reference covers the 32 bytes that are read.
        let (a, b) =
            unsafe { (_mm256_loadu_si256(a.as_ptr().cast()), _mm256_loadu_si256(b.as_ptr().cast())) };
        _mm512_inserti64x4::<1>(_mm512_castsi256_si512(a), b)
    }

    /// The low halves and the high halves of four elements.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn load<T: AsRef<Words>>(v: &[T]) -> [W; 2] {
        let (a, b) = (pair(v[0].as_ref(), v[1].as_ref()), pair(v[2].as_ref(), v[3].as_ref()));
        [_mm512_shuffle_i64x2::<0x88>(a, b), _mm512_shuffle_i64x2::<0xdd>(a, b)]
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn store<T: Element>(v: &mut [T], x: [W; 2]) {
        let a = _mm512_permutex2var_epi64(x[0], _mm512_set_epi64(11, 10, 3, 2, 9, 8, 1, 0), x[1]);
        let b = _mm512_permutex2var_epi64(x[0], _mm512_set_epi64(15, 14, 7, 6, 13, 12, 5, 4), x[1]);
        // SAFETY: each reference covers the 32 bytes that are written.
        unsafe {
            _mm256_storeu_si256(v[0].as_mut().as_mut_ptr().cast(), _mm512_castsi512_si256(a));
            _mm256_storeu_si256(v[1].as_mut().as_mut_ptr().cast(), _mm512_extracti64x4_epi64::<1>(a));
            _mm256_storeu_si256(v[2].as_mut().as_mut_ptr().cast(), _mm512_castsi512_si256(b));
            _mm256_storeu_si256(v[3].as_mut().as_mut_ptr().cast(), _mm512_extracti64x4_epi64::<1>(b));
        }
    }

    /// Adds the low, middle and high parts of a b.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn two(sum: &mut [W; 3], a: W, b: W) {
        sum[0] = _mm512_xor_si512(sum[0], _mm512_clmulepi64_epi128::<0x00>(a, b));
        sum[1] =
            three(sum[1], _mm512_clmulepi64_epi128::<0x01>(a, b), _mm512_clmulepi64_epi128::<0x10>(a, b));
        sum[2] = _mm512_xor_si512(sum[2], _mm512_clmulepi64_epi128::<0x11>(a, b));
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn parts(sum: &mut [[W; 3]; 3], a: [W; 2], b: [W; 2]) {
        two(&mut sum[0], a[0], b[0]);
        two(&mut sum[1], _mm512_xor_si512(a[0], a[1]), _mm512_xor_si512(b[0], b[1]));
        two(&mut sum[2], a[1], b[1]);
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn join(p: &[[W; 3]; 3]) -> [W; 4] {
        let [low, middle, high] = *p;
        let (m0, m2) = (three(middle[0], low[0], high[0]), three(middle[2], low[2], high[2]));
        let m1 = three(middle[1], low[1], high[1]);
        [
            _mm512_xor_si512(low[0], _mm512_bslli_epi128::<8>(low[1])),
            three(low[2], m0, _mm512_alignr_epi8::<8>(m1, low[1])),
            three(high[0], m2, _mm512_alignr_epi8::<8>(high[1], m1)),
            _mm512_xor_si512(high[2], _mm512_bsrli_epi128::<8>(high[1])),
        ]
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn carry(x: W) -> W {
        three(_mm512_srli_epi64::<62>(x), _mm512_srli_epi64::<59>(x), _mm512_srli_epi64::<54>(x))
    }

    /// a + b + x (x^10 + x^5 + x^2 + 1), cut to words.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn spread(a: W, b: W, x: W) -> W {
        let shifts = three(_mm512_slli_epi64::<2>(x), _mm512_slli_epi64::<5>(x), _mm512_slli_epi64::<10>(x));
        _mm512_xor_si512(three(a, b, x), shifts)
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn reduce(p: [W; 4]) -> [W; 2] {
        let top = carry(p[3]);
        let low = _mm512_xor_si512(p[2], _mm512_bsrli_epi128::<8>(top));
        let next = carry(low);
        [
            spread(p[0], _mm512_bslli_epi128::<8>(next), low),
            spread(p[1], _mm512_alignr_epi8::<8>(top, next), p[3]),
        ]
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn times(a: [W; 2], b: [W; 2]) -> [W; 2] {
        let mut p = [[_mm512_setzero_si512(); 3]; 3];
        parts(&mut p, a, b);
        reduce(join(&p))
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn dot_on<T: AsRef<Words>>(a: &[T], b: &[T]) -> [u64; 8] {
        let n = if a.len() < b.len() { a.len() } else { b.len() };
        let mut sum = [[_mm512_setzero_si512(); 3]; 3];
        for i in 0..n / 4 {
            parts(&mut sum, load(&a[4 * i..4 * i + 4]), load(&b[4 * i..4 * i + 4]));
        }
        let p = join(&sum);
        // Each step halves the number of lanes, and leaves the four quarters of the product in order.
        let (x, y) = (halve(p[0], p[1]), halve(p[2], p[3]));
        let all = _mm512_xor_si512(_mm512_shuffle_i64x2::<0x88>(x, y), _mm512_shuffle_i64x2::<0xdd>(x, y));
        // SAFETY: the vector has the size of eight words.
        let mut out = unsafe { core::mem::transmute::<W, [u64; 8]>(all) };
        if n % 4 != 0 {
            let rest = hard::dot(&a[n - n % 4..n], &b[n - n % 4..n]);
            for w in 0..8 {
                out[w] ^= rest[w];
            }
        }
        out
    }

    /// Two sums of two lanes of a, then two of b.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn halve(a: W, b: W) -> W {
        _mm512_xor_si512(_mm512_shuffle_i64x2::<0x44>(a, b), _mm512_shuffle_i64x2::<0xee>(a, b))
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn times_on<T: Element>(out: &mut [T], a: &[T], b: &[T]) {
        for i in 0..out.len() / 4 {
            store(&mut out[4 * i..4 * i + 4], times(load(&a[4 * i..4 * i + 4]), load(&b[4 * i..4 * i + 4])));
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn each_on<T: Element>(out: &mut [T], b: &[T]) {
        for i in 0..out.len() / 4 {
            let p = times(load(&out[4 * i..4 * i + 4]), load(&b[4 * i..4 * i + 4]));
            store(&mut out[4 * i..4 * i + 4], p);
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn square_on<T: Element>(out: &mut [T], a: &[T]) {
        for i in 0..out.len() / 4 {
            let [x, y] = load(&a[4 * i..4 * i + 4]);
            let low = [_mm512_clmulepi64_epi128::<0x00>(x, x), _mm512_clmulepi64_epi128::<0x11>(x, x)];
            let high = [_mm512_clmulepi64_epi128::<0x00>(y, y), _mm512_clmulepi64_epi128::<0x11>(y, y)];
            store(&mut out[4 * i..4 * i + 4], reduce([low[0], low[1], high[0], high[1]]));
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn scale_on<T: Element>(out: &mut [T], d: &[T], s: &Words) {
        let [low, high] = spread_out(s);
        for i in 0..out.len() / 4 {
            let (p, x) = (times(load(&d[4 * i..4 * i + 4]), [low, high]), load(&out[4 * i..4 * i + 4]));
            store(&mut out[4 * i..4 * i + 4], [_mm512_xor_si512(p[0], x[0]), _mm512_xor_si512(p[1], x[1])]);
        }
    }

    /// Four copies of one element.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    #[inline]
    fn spread_out(s: &Words) -> [W; 2] {
        let low = _mm512_broadcast_i32x4(_mm_set_epi64x(s[1] as i64, s[0] as i64));
        [low, _mm512_broadcast_i32x4(_mm_set_epi64x(s[3] as i64, s[2] as i64))]
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn mix_on<T: Element>(v: &mut [T], w: &[T], size: usize, count: usize) {
        let mut weights = [[_mm512_setzero_si512(); 2]; 8];
        for m in 0..w.len() {
            weights[m] = spread_out(w[m].as_ref());
        }
        for i in 0..count / 4 {
            let mut sum = [[_mm512_setzero_si512(); 3]; 3];
            for m in 0..w.len() {
                parts(&mut sum, load(&v[m * size + 4 * i..m * size + 4 * i + 4]), weights[m]);
            }
            store(&mut v[4 * i..4 * i + 4], reduce(join(&sum)));
        }
    }

    // SAFETY, for the calls below: the crate calls them only after found has given true.

    #[inline(always)]
    pub fn dot<T: AsRef<Words>>(a: &[T], b: &[T]) -> [u64; 8] {
        unsafe { dot_on(a, b) }
    }

    #[inline(always)]
    pub fn inner<T: AsRef<Words>>(a: &[T], b: &[T]) -> Words {
        super::reduce(&dot(a, b))
    }

    #[inline(always)]
    pub fn times_into<T: Element>(out: &mut [T], a: &[T], b: &[T]) {
        let from = out.len() - out.len() % 4;
        unsafe { times_on(out, a, b) };
        hard::times_into(&mut out[from..], &a[from..], &b[from..]);
    }

    #[inline(always)]
    pub fn times_each<T: Element>(out: &mut [T], b: &[T]) {
        let from = out.len() - out.len() % 4;
        unsafe { each_on(out, b) };
        hard::times_each(&mut out[from..], &b[from..]);
    }

    #[inline(always)]
    pub fn square_into<T: Element>(out: &mut [T], a: &[T]) {
        let from = out.len() - out.len() % 4;
        unsafe { square_on(out, a) };
        hard::square_into(&mut out[from..], &a[from..]);
    }

    #[inline(always)]
    pub fn scale_add<T: Element>(out: &mut [T], d: &[T], s: &Words) {
        let from = out.len() - out.len() % 4;
        unsafe { scale_on(out, d, s) };
        hard::scale_add(&mut out[from..], &d[from..], s);
    }

    #[inline(always)]
    pub fn mix<T: Element>(v: &mut [T], w: &[T], size: usize, count: usize) {
        unsafe { mix_on(v, w, size, count) };
        hard::mix(&mut v[count - count % 4..], w, size, count % 4);
    }
}
