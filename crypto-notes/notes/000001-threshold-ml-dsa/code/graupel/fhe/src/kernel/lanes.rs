//! Vectors of 32-bit words: 8 lanes with AVX2 and 16 with AVX-512.
//!
//! The wide kernel is written once, over the trait Lanes. Each of its calls runs inside Lanes::run, which
//! compiles the call for the processor's vector instructions. For speed, what executes them in the loops of a
//! call is marked inline(always) or enables them itself. Scalar helpers and Wide::new's set-up need no mark.
//!
//! All arithmetic is on integers. The instructions that are named for floating point (movshdup, shufps) move
//! words and compute nothing.
//!
//! Safety. The methods below execute vector instructions. The kernel reaches them only through run, and calls
//! run only once detected has returned true. Loads and stores take references to arrays of the vector's size.
#![allow(unsafe_code)]
use core::arch::asm;
use core::arch::x86_64::*;

/// Two vectors whose lanes are partners in one stage of a transform.
pub type Pair<V> = (V, V);

/// The vector instructions of one kind, over which the wide kernel is written.
///
/// # Safety
///
/// Each method but detected and run executes vector instructions, so it may run only under run, after detected has
/// returned true. The kernel keeps this: every vector is made inside a body of calls! or inside Wide::new's call of
/// run, and the methods reach no code outside the kernel.
pub unsafe trait Lanes: Copy + Send + Sync + 'static {
    /// The words of a vector.
    const LANES: usize;
    /// An array of LANES words, the unit of loads and stores.
    type Words: Copy + Default + AsRef<[u32]> + AsMut<[u32]>;

    /// Whether this processor has the instructions.
    fn detected() -> bool;
    /// Runs work, compiled for the instructions. Safety: detected has returned true.
    unsafe fn run<T>(work: impl FnOnce() -> T) -> T;

    /// The whole vectors of a slice.
    fn view(words: &[u32]) -> &[Self::Words];
    fn view_mut(words: &mut [u32]) -> &mut [Self::Words];
    fn load(words: &Self::Words) -> Self;
    fn store(self, words: &mut Self::Words);
    /// load(words).odd(), in one step that needs no arithmetic unit.
    fn load_odd(words: &Self::Words) -> Self;
    /// The first LANES bytes, one in each lane.
    fn bytes(bytes: &[u8]) -> Self;
    /// One word in each lane, or one 64-bit word in each pair of lanes.
    fn each(x: u32) -> Self;
    fn each64(x: u64) -> Self;

    /// Sums and differences modulo 2^32 in each lane, or modulo 2^64 in each pair of lanes.
    fn add(self, o: Self) -> Self;
    fn sub(self, o: Self) -> Self;
    fn add64(self, o: Self) -> Self;
    fn sub64(self, o: Self) -> Self;
    /// The lesser word of each lane, read without sign.
    fn min(self, o: Self) -> Self;
    /// The 64-bit products of the even lanes, read without sign and with sign.
    fn mul(self, o: Self) -> Self;
    fn mul_signed(self, o: Self) -> Self;
    /// Each odd lane, in its own place and in the even lane below it.
    fn odd(self) -> Self;
    /// The odd lanes of e in the even lanes, and the odd lanes of o in their own.
    fn high(e: Self, o: Self) -> Self;
    /// Each 64-bit word less c if it is c or more, read without sign.
    fn fold(self, c: Self) -> Self;
    /// The low word of the product in each lane.
    fn mul_low(self, o: Self) -> Self;
    /// In each lane, the product of the high halves plus that of the low halves, read as signed words of 16 bits.
    fn mul_halves(self, o: Self) -> Self;
    /// Each signed word over 2 to the power in its lane of o, rounded down.
    fn shift(self, o: Self) -> Self;
    /// Lane i takes lane index[i] modulo LANES.
    fn permute(self, index: Self) -> Self;

    /// For an odd p of b bits, with b from 3 to 30: w = 2^(14 + b) / p, rounded down and so below 2^15, in the high
    /// half of a word, then 2^(b - 3) and b - 2.
    #[inline(always)]
    fn reciprocal(p: u32) -> [Self; 3] {
        let b = p.ilog2() + 1;
        let w = ((1 << (14 + b)) / p as u64) as u32;
        [Self::each(w << 16), Self::each(1 << (b - 3)), Self::each(b - 2)]
    }
    /// x - q p for signed words x, below p/2 + 2^18 in size. q is the integer nearest to h w / 2^(b - 2), for the
    /// high half h of x. Times p, that value is x up to 2^16 for the low half of x and 2^17 for the rounding of w.
    #[inline(always)]
    fn centre(self, p: Self, [w, half, bits]: [Self; 3]) -> Self {
        self.sub(self.mul_halves(w).add(half).shift(bits).mul_low(p))
    }

    /// Moves words between two vectors so that words GAP places apart, with GAP below LANES, meet in one
    /// lane. The moves follow each other from GAP = LANES / 2 down to 1, and zip undoes unzip.
    fn unzip<const GAP: usize>(x: Pair<Self>) -> Pair<Self>;
    fn zip<const GAP: usize>(x: Pair<Self>) -> Pair<Self>;
    /// All moves at once, and their undoing.
    fn unzip_all(x: Pair<Self>) -> Pair<Self>;
    fn zip_all(x: Pair<Self>) -> Pair<Self>;
}

/// Asks the caches for the line that lies this many words after the start of a slice. The line need not
/// exist.
#[inline(always)]
pub fn prefetch(words: &[u32], ahead: usize) {
    // SAFETY: a prefetch reads nothing and never faults.
    unsafe { _mm_prefetch::<_MM_HINT_T1>(words.as_ptr().wrapping_add(ahead).cast()) }
}

/// The methods that are one instruction on two vectors.
macro_rules! binary {
    ($($name:ident = $instruction:ident),*) => {$(
        #[inline(always)]
        fn $name(self, o: Self) -> Self {
            // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
            Self(unsafe { $instruction(self.0, o.0) })
        }
    )*};
}

/// A method that names its instruction. The products and load_odd do so, since a compiler is free to turn an
/// intrinsic into a longer sequence with the same result.
macro_rules! named {
    ($name:ident, $text:literal, $features:literal, $vector:ty, $register:ident) => {
        #[inline(always)]
        fn $name(self, o: Self) -> Self {
            #[inline]
            #[target_feature(enable = $features)]
            fn instruction(a: $vector, b: $vector) -> $vector {
                let out;
                // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
                unsafe {
                    asm!($text, lateout($register) out, in($register) a, in($register) b,
                        options(pure, nomem, nostack, preserves_flags))
                };
                out
            }
            // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
            Self(unsafe { instruction(self.0, o.0) })
        }
    };
}

/// The methods that differ between the two types in their names and sizes alone.
macro_rules! common {
    ($lanes:literal, $features:literal, $vector:ty, $register:ident,
        $load:ident, $store:ident, $each:ident, $each64:ident, $widen:ident) => {
        const LANES: usize = $lanes;
        type Words = [u32; $lanes];

        #[inline(always)]
        unsafe fn run<T>(work: impl FnOnce() -> T) -> T {
            #[target_feature(enable = $features)]
            fn with_features<T>(work: impl FnOnce() -> T) -> T {
                work()
            }
            // SAFETY: the caller of run promises that detected has returned true.
            unsafe { with_features(work) }
        }
        #[inline(always)]
        fn view(words: &[u32]) -> &[Self::Words] {
            words.as_chunks().0
        }
        #[inline(always)]
        fn view_mut(words: &mut [u32]) -> &mut [Self::Words] {
            words.as_chunks_mut().0
        }
        #[inline(always)]
        fn load(words: &Self::Words) -> Self {
            // SAFETY: Lanes' contract (this runs under run), and the pointer spans one array of the vector's size.
            Self(unsafe { $load(words.as_ptr().cast()) })
        }
        #[inline(always)]
        fn store(self, words: &mut Self::Words) {
            // SAFETY: Lanes' contract (this runs under run), and the pointer spans one array of the vector's size.
            unsafe { $store(words.as_mut_ptr().cast(), self.0) }
        }
        #[inline(always)]
        fn load_odd(words: &Self::Words) -> Self {
            #[inline]
            #[target_feature(enable = $features)]
            fn instruction(words: &[u32; $lanes]) -> $vector {
                let out;
                // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
                unsafe {
                    asm!("vmovshdup {}, [{}]", out($register) out, in(reg) words.as_ptr(),
                        options(pure, readonly, nostack, preserves_flags))
                };
                out
            }
            // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
            Self(unsafe { instruction(words) })
        }
        named!(mul, "vpmuludq {}, {}, {}", $features, $vector, $register);
        named!(mul_signed, "vpmuldq {}, {}, {}", $features, $vector, $register);
        #[inline(always)]
        fn bytes(bytes: &[u8]) -> Self {
            let bytes: &[u8; $lanes] = bytes.first_chunk().expect("a byte for each lane");
            // SAFETY: Lanes' contract (this runs under run), and the pointer spans one array of the vector's size.
            Self(unsafe { $widen(bytes.as_ptr()) })
        }
        #[inline(always)]
        fn each(x: u32) -> Self {
            // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
            Self(unsafe { $each(x as i32) })
        }
        #[inline(always)]
        fn each64(x: u64) -> Self {
            // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
            Self(unsafe { $each64(x as i64) })
        }
    };
}

/// Eight lanes.
#[derive(Clone, Copy)]
pub struct Avx2(__m256i);

#[inline(always)]
unsafe fn widen8(bytes: *const u8) -> __m256i {
    // SAFETY: Lanes' contract (this runs under run), and the pointer spans one array of the vector's size.
    unsafe { _mm256_cvtepu8_epi32(_mm_loadl_epi64(bytes.cast())) }
}

// SAFETY: the methods are those of AVX2, which run asks for.
unsafe impl Lanes for Avx2 {
    common!(
        8,
        "avx2,fma",
        __m256i,
        ymm_reg,
        _mm256_loadu_si256,
        _mm256_storeu_si256,
        _mm256_set1_epi32,
        _mm256_set1_epi64x,
        widen8
    );
    binary!(
        add = _mm256_add_epi32,
        sub = _mm256_sub_epi32,
        add64 = _mm256_add_epi64,
        sub64 = _mm256_sub_epi64
    );
    binary!(min = _mm256_min_epu32, shift = _mm256_srav_epi32);
    binary!(mul_low = _mm256_mullo_epi32, mul_halves = _mm256_madd_epi16);
    binary!(permute = _mm256_permutevar8x32_epi32);

    fn detected() -> bool {
        is_x86_feature_detected!("avx2") && is_x86_feature_detected!("fma")
    }
    #[inline(always)]
    fn odd(self) -> Self {
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        Self(unsafe { _mm256_castps_si256(_mm256_movehdup_ps(_mm256_castsi256_ps(self.0))) })
    }
    #[inline(always)]
    fn high(e: Self, o: Self) -> Self {
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        Self(unsafe { _mm256_blend_epi32::<0xAA>(e.odd().0, o.0) })
    }
    #[inline(always)]
    fn fold(self, c: Self) -> Self {
        // The comparison reads signs, so both sides move by 2^63.
        let bias = Self::each64(1 << 63);
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        let below = unsafe { _mm256_cmpgt_epi64(c.add64(bias).0, self.add64(bias).0) };
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        self.sub64(Self(unsafe { _mm256_andnot_si256(below, c.0) }))
    }
    #[inline(always)]
    fn unzip<const GAP: usize>((Self(a), Self(b)): Pair<Self>) -> Pair<Self> {
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        unsafe {
            let (x, y) = (_mm256_castsi256_ps(a), _mm256_castsi256_ps(b));
            let (low, high) = match GAP {
                4 => (_mm256_permute2x128_si256::<0x20>(a, b), _mm256_permute2x128_si256::<0x31>(a, b)),
                2 => (_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b)),
                _ => (
                    _mm256_castps_si256(_mm256_shuffle_ps::<0x88>(x, y)),
                    _mm256_castps_si256(_mm256_shuffle_ps::<0xDD>(x, y)),
                ),
            };
            (Self(low), Self(high))
        }
    }
    #[inline(always)]
    fn zip<const GAP: usize>(x: Pair<Self>) -> Pair<Self> {
        match GAP {
            // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
            1 => unsafe {
                (Self(_mm256_unpacklo_epi32(x.0.0, x.1.0)), Self(_mm256_unpackhi_epi32(x.0.0, x.1.0)))
            },
            _ => Self::unzip::<GAP>(x),
        }
    }
    #[inline(always)]
    fn unzip_all(x: Pair<Self>) -> Pair<Self> {
        Self::unzip::<1>(Self::unzip::<2>(Self::unzip::<4>(x)))
    }
    #[inline(always)]
    fn zip_all(x: Pair<Self>) -> Pair<Self> {
        Self::zip::<4>(Self::zip::<2>(Self::zip::<1>(x)))
    }
}

/// Sixteen lanes.
#[derive(Clone, Copy)]
pub struct Avx512(__m512i);

#[inline(always)]
unsafe fn widen16(bytes: *const u8) -> __m512i {
    // SAFETY: Lanes' contract (this runs under run), and the pointer spans one array of the vector's size.
    unsafe { _mm512_cvtepu8_epi32(_mm_loadu_si128(bytes.cast())) }
}

impl Avx512 {
    /// Lane i of the result takes word index[i] of the pair, whose second vector holds the words 16 to 31.
    #[inline(always)]
    fn pick((a, b): Pair<Self>, index: &[[u32; 16]; 2]) -> Pair<Self> {
        let (low, high) = (Self::load(&index[0]).0, Self::load(&index[1]).0);
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        unsafe {
            (Self(_mm512_permutex2var_epi32(a.0, low, b.0)), Self(_mm512_permutex2var_epi32(a.0, high, b.0)))
        }
    }
}

// SAFETY: the methods are those of AVX-512, which run asks for.
unsafe impl Lanes for Avx512 {
    common!(
        16,
        "avx512f,avx512bw,avx2,fma",
        __m512i,
        zmm_reg,
        _mm512_loadu_si512,
        _mm512_storeu_si512,
        _mm512_set1_epi32,
        _mm512_set1_epi64,
        widen16
    );
    binary!(
        add = _mm512_add_epi32,
        sub = _mm512_sub_epi32,
        add64 = _mm512_add_epi64,
        sub64 = _mm512_sub_epi64
    );
    binary!(min = _mm512_min_epu32, shift = _mm512_srav_epi32);
    binary!(mul_low = _mm512_mullo_epi32, mul_halves = _mm512_madd_epi16);

    fn detected() -> bool {
        is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512bw") && Avx2::detected()
    }
    #[inline(always)]
    fn odd(self) -> Self {
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        Self(unsafe { _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(self.0))) })
    }
    #[inline(always)]
    fn high(e: Self, o: Self) -> Self {
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        unsafe {
            let (e, o) = (_mm512_castsi512_ps(e.0), _mm512_castsi512_ps(o.0));
            Self(_mm512_castps_si512(_mm512_mask_movehdup_ps(o, 0x5555, e)))
        }
    }
    #[inline(always)]
    fn fold(self, c: Self) -> Self {
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        Self(unsafe { _mm512_min_epu64(self.0, self.sub64(c).0) })
    }
    #[inline(always)]
    fn permute(self, index: Self) -> Self {
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        Self(unsafe { _mm512_permutexvar_epi32(index.0, self.0) })
    }
    #[inline(always)]
    fn unzip<const GAP: usize>((Self(a), Self(b)): Pair<Self>) -> Pair<Self> {
        // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
        unsafe {
            let (x, y) = (_mm512_castsi512_ps(a), _mm512_castsi512_ps(b));
            let (low, high) = match GAP {
                8 => (_mm512_shuffle_i32x4::<0x44>(a, b), _mm512_shuffle_i32x4::<0xEE>(a, b)),
                4 => (_mm512_shuffle_i32x4::<0x88>(a, b), _mm512_shuffle_i32x4::<0xDD>(a, b)),
                2 => (_mm512_unpacklo_epi64(a, b), _mm512_unpackhi_epi64(a, b)),
                _ => (
                    _mm512_castps_si512(_mm512_shuffle_ps::<0x88>(x, y)),
                    _mm512_castps_si512(_mm512_shuffle_ps::<0xDD>(x, y)),
                ),
            };
            (Self(low), Self(high))
        }
    }
    #[inline(always)]
    fn zip<const GAP: usize>(x: Pair<Self>) -> Pair<Self> {
        const QUARTERS: [[u32; 16]; 2] = [
            [0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23],
            [8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31],
        ];
        match GAP {
            4 => Self::pick(x, &QUARTERS),
            // SAFETY: Lanes' contract: this runs under run, so the processor has the instructions.
            1 => unsafe {
                (Self(_mm512_unpacklo_epi32(x.0.0, x.1.0)), Self(_mm512_unpackhi_epi32(x.0.0, x.1.0)))
            },
            _ => Self::unzip::<GAP>(x),
        }
    }
    #[inline(always)]
    fn unzip_all(x: Pair<Self>) -> Pair<Self> {
        const WORDS: [[u32; 16]; 2] = [
            [0, 4, 2, 6, 16, 20, 18, 22, 8, 12, 10, 14, 24, 28, 26, 30],
            [1, 5, 3, 7, 17, 21, 19, 23, 9, 13, 11, 15, 25, 29, 27, 31],
        ];
        Self::pick(x, &WORDS)
    }
    #[inline(always)]
    fn zip_all(x: Pair<Self>) -> Pair<Self> {
        const PLACES: [[u32; 16]; 2] = [
            [0, 16, 2, 18, 1, 17, 3, 19, 8, 24, 10, 26, 9, 25, 11, 27],
            [4, 20, 6, 22, 5, 21, 7, 23, 12, 28, 14, 30, 13, 29, 15, 31],
        ];
        Self::pick(x, &PLACES)
    }
}
