//! Kernels on vector instructions of x86-64. Each public function tests that the processor has its instructions, and
//! gives false if it lacks them.
use crate::keccak;
use crate::keccak::RATE;
use crate::keccak::Word;
use crate::small::Factor;
use core::arch::x86_64::*;
use std::is_x86_feature_detected as has;

/// The methods run only inside functions that enable AVX2.
#[derive(Clone, Copy)]
struct Four(__m256i);

impl Word for Four {
    #[inline(always)]
    fn splat(x: u64) -> Four {
        Four(unsafe { _mm256_set1_epi64x(x as i64) })
    }
    #[inline(always)]
    fn xor(self, b: Four) -> Four {
        Four(unsafe { _mm256_xor_si256(self.0, b.0) })
    }
    #[inline(always)]
    fn chi(self, b: Four, c: Four) -> Four {
        Four(unsafe { _mm256_xor_si256(self.0, _mm256_andnot_si256(b.0, c.0)) })
    }
    #[inline(always)]
    fn turn<const N: i32, const M: i32>(self) -> Four {
        Four(unsafe { _mm256_or_si256(_mm256_slli_epi64::<N>(self.0), _mm256_srli_epi64::<M>(self.0)) })
    }
}

/// The methods run only inside functions that enable AVX-512.
#[derive(Clone, Copy)]
struct Eight(__m512i);

impl Word for Eight {
    #[inline(always)]
    fn splat(x: u64) -> Eight {
        Eight(unsafe { _mm512_set1_epi64(x as i64) })
    }
    #[inline(always)]
    fn xor(self, b: Eight) -> Eight {
        Eight(unsafe { _mm512_xor_si512(self.0, b.0) })
    }
    #[inline(always)]
    fn chi(self, b: Eight, c: Eight) -> Eight {
        Eight(unsafe { _mm512_ternarylogic_epi64::<0xd2>(self.0, b.0, c.0) })
    }
    #[inline(always)]
    fn turn<const N: i32, const M: i32>(self) -> Eight {
        Eight(unsafe { _mm512_rol_epi64::<N>(self.0) })
    }
}

/// Words of several states, aligned for vectors: word w of state l stands at [w].0[l].
#[derive(Clone, Copy)]
#[repr(C, align(32))]
pub struct Lanes4(pub [u64; 4]);

/// The same for eight states.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
pub struct Lanes8(pub [u64; 8]);

macro_rules! squeeze {
    ($name:ident, $feature:tt, $lanes:ty, $word:ty) => {
        /// keccak::squeeze on several states side by side.
        pub fn $name<const ROUNDS: usize>(state: &mut [$lanes; 25], out: &mut [[$lanes; RATE]]) -> bool {
            #[target_feature(enable = $feature)]
            fn run<const ROUNDS: usize>(state: &mut [$word; 25], out: &mut [[$word; RATE]]) {
                keccak::squeeze::<$word, ROUNDS>(state, out);
            }
            // Both types have one size and alignment, and take all strings of bits.
            has!($feature)
                && unsafe {
                    let blocks = core::slice::from_raw_parts_mut(out.as_mut_ptr().cast(), out.len());
                    run::<ROUNDS>(&mut *state.as_mut_ptr().cast(), blocks);
                    true
                }
        }
    };
}
squeeze!(four, "avx2", Lanes4, Four);
squeeze!(eight, "avx512f", Lanes8, Eight);

/// The round keys of AES-256.
pub struct Schedule([__m128i; 15]);

impl Schedule {
    /// Expands a key, by the last round of the cipher on copies of one word.
    pub fn new(key: &[u8; 32]) -> Option<Schedule> {
        #[target_feature(enable = "aes,avx2")]
        fn run(first: __m128i, second: __m128i) -> Schedule {
            let (mut k, mut constant) = ([first; 15], _mm_set1_epi32(1));
            k[1] = second;
            for i in 2..15 {
                let word = if i % 2 == 0 {
                    let turned = _mm_shuffle_epi8(k[i - 1], _mm_set1_epi32(0x0c0f0e0d));
                    let out = _mm_aesenclast_si128(turned, constant);
                    constant = _mm_slli_epi32::<1>(constant);
                    out
                } else {
                    _mm_aesenclast_si128(_mm_shuffle_epi32::<0xff>(k[i - 1]), _mm_setzero_si128())
                };
                let sums = _mm_xor_si128(k[i - 2], _mm_slli_si128::<4>(k[i - 2]));
                k[i] = _mm_xor_si128(_mm_xor_si128(sums, _mm_slli_si128::<8>(sums)), word);
            }
            Schedule(k)
        }
        let halves: *const __m128i = key.as_ptr().cast();
        (has!("aes") && has!("avx2"))
            .then(|| unsafe { run(_mm_loadu_si128(halves), _mm_loadu_si128(halves.add(1))) })
    }
}

/// The planes of bits of points in GF(32).
pub const PLANES: usize = 5;

macro_rules! pour {
    ($name:ident, $features:tt, ($($feature:tt),*), $vector:ty, $spread:expr, $start:expr, $step:expr, $add:ident, $xor:ident,
     $round:ident, $last:ident, $load:ident, $store:ident) => {
        /// AES-256 in counter mode, where block i is the encryption of i in 16 bytes, low end first. room holds five
        /// planes of one length, a multiple of 512 bytes. At weight 0 the stream is written to the first plane. Else it
        /// is added to each plane whose bit is set in the weight, which adds the weight times each bit of the stream
        /// to a point in GF(32).
        pub fn $name(key: &Schedule, weight: u8, room: &mut [u8]) -> bool {
            #[target_feature(enable = $features)]
            unsafe fn run(key: &Schedule, weight: u8, room: *mut $vector, len: usize) {
                let mut keys: [$vector; 15] = [$step; 15];
                for r in 0..15 {
                    keys[r] = $spread(key.0[r]);
                }
                let mut counter = $start;
                for at in (0..len).step_by(8) {
                    let mut x = [counter; 8];
                    for i in 0..8 {
                        x[i] = $xor(counter, keys[0]);
                        counter = $add(counter, $step);
                    }
                    for r in 1..14 {
                        for i in 0..8 {
                            x[i] = $round(x[i], keys[r]);
                        }
                    }
                    for i in 0..8 {
                        x[i] = $last(x[i], keys[14]);
                    }
                    if weight == 0 {
                        for i in 0..8 {
                            unsafe { $store(room.add(at + i), x[i]) };
                        }
                    }
                    for c in 0..PLANES {
                        if (weight >> c) & 1 == 1 {
                            for i in 0..8 {
                                let place = unsafe { room.add(c * len + at + i) };
                                unsafe { $store(place, $xor($load(place), x[i])) };
                            }
                        }
                    }
                }
            }
            assert!(room.len().is_multiple_of(512 * PLANES));
            // All places lie under PLANES * len vectors, the length of room.
            $(has!($feature) &&)* unsafe {
                run(key, weight, room.as_mut_ptr().cast(), room.len() / PLANES / size_of::<$vector>());
                true
            }
        }
    };
}
pour!(
    pour128,
    "aes,avx2",
    ("aes", "avx2"),
    __m128i,
    core::convert::identity,
    _mm_setzero_si128(),
    _mm_set_epi64x(0, 1),
    _mm_add_epi64,
    _mm_xor_si128,
    _mm_aesenc_si128,
    _mm_aesenclast_si128,
    _mm_loadu_si128,
    _mm_storeu_si128
);
pour!(
    pour512,
    "vaes,avx512f",
    ("vaes", "avx512f"),
    __m512i,
    _mm512_broadcast_i32x4,
    _mm512_set_epi64(0, 3, 0, 2, 0, 1, 0, 0),
    _mm512_set_epi64(0, 4, 0, 4, 0, 4, 0, 4),
    _mm512_add_epi64,
    _mm512_xor_si512,
    _mm512_aesenc_epi128,
    _mm512_aesenclast_epi128,
    _mm512_loadu_si512,
    _mm512_storeu_si512
);

/// Elements of a row.
pub const ROW: usize = 1024;
/// A row of elements of a small field.
pub type Row = [u8; ROW];

/// Adds the rows times their factors to out, by one instruction of GFNI for 64 products.
pub fn add_by_matrices(out: &mut Row, terms: &[(&Row, &Factor)]) -> bool {
    #[target_feature(enable = "gfni,avx512f")]
    fn run(out: &mut Row, terms: &[(&Row, &Factor)]) {
        let (to, mut sums) = (out.as_mut_ptr().cast::<__m512i>(), [_mm512_setzero_si512(); ROW / 64]);
        for l in 0..ROW / 64 {
            sums[l] = unsafe { _mm512_loadu_si512(to.add(l)) };
        }
        for (row, factor) in terms {
            let matrix = _mm512_set1_epi64(factor.matrix as i64);
            for l in 0..ROW / 64 {
                let x = unsafe { _mm512_loadu_si512(row.as_ptr().cast::<__m512i>().add(l)) };
                sums[l] = _mm512_xor_si512(sums[l], _mm512_gf2p8affine_epi64_epi8::<0>(x, matrix));
            }
        }
        for l in 0..ROW / 64 {
            unsafe { _mm512_storeu_si512(to.add(l), sums[l]) };
        }
    }
    has!("gfni")
        && has!("avx512f")
        && unsafe {
            run(out, terms);
            true
        }
}

/// The same by two tables of 16 bytes, on AVX2.
pub fn add_by_tables(out: &mut Row, terms: &[(&Row, &Factor)]) -> bool {
    #[target_feature(enable = "avx2")]
    fn run(out: &mut Row, terms: &[(&Row, &Factor)]) {
        let (to, four) = (out.as_mut_ptr().cast::<__m256i>(), _mm256_set1_epi8(15));
        for at in (0..ROW / 32).step_by(8) {
            let mut sums = [four; 8];
            for l in 0..8 {
                sums[l] = unsafe { _mm256_loadu_si256(to.add(at + l)) };
            }
            for (row, factor) in terms {
                let tables: *const __m128i = factor.tables.as_ptr().cast();
                let low = _mm256_broadcastsi128_si256(unsafe { _mm_loadu_si128(tables) });
                let high = _mm256_broadcastsi128_si256(unsafe { _mm_loadu_si128(tables.add(1)) });
                for l in 0..8 {
                    let x = unsafe { _mm256_loadu_si256(row.as_ptr().cast::<__m256i>().add(at + l)) };
                    let a = _mm256_shuffle_epi8(low, _mm256_and_si256(x, four));
                    let b = _mm256_shuffle_epi8(high, _mm256_and_si256(_mm256_srli_epi16::<4>(x), four));
                    sums[l] = _mm256_xor_si256(sums[l], _mm256_xor_si256(a, b));
                }
            }
            for l in 0..8 {
                unsafe { _mm256_storeu_si256(to.add(at + l), sums[l]) };
            }
        }
    }
    has!("avx2")
        && unsafe {
            run(out, terms);
            true
        }
}
