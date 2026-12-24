//! Carry-less multiplication, GF(2^8) arithmetic and AES rounds.
//!
//! Each intrinsic uses, in this order: the instructions of a smaller width when this crate's build has them
//! (PCLMULQDQ, 256-bit VPCLMULQDQ, AES-NI, 256-bit VAES, GFNI with AVX; on aarch64 PMULL and AESE/AESMC under the
//! target feature aes), inlined; otherwise, when the CPU running the program has them (checked at each call, a
//! cached test), a function compiled for them and called; otherwise an AVX2 routine where the build has AVX2
//! (GF2P8AFFINEQB and GF2P8MULB); otherwise plain Rust. The run-time check is never made for a wider instruction
//! when the build already has a narrower hardware one. Every path gives the instruction's bits exactly.
//!
//! Not constant time: the AVX2 GF2P8AFFINEQB emulation branches on its operands (it recognises the two bit-transpose
//! constants in x and one matrix repeated across the quadwords of a, and takes shorter paths for them), so its time
//! depends on the data. The run-time checks branch only on the CPU. The plain Rust versions and the other AVX2 and
//! hardware paths neither branch nor index memory on the data.
#![allow(dead_code, unused_unsafe)] // each build uses only the helpers of its own paths
use super::*;

/// Whether the CPU has all of the named features, cached per call site in a static so that the check is one relaxed
/// load inline (std's detection runs once, on the first call).
#[allow(unused_macros)]
macro_rules! has {
    ($($f:tt),+) => {{
        static CACHE: core::sync::atomic::AtomicU8 = core::sync::atomic::AtomicU8::new(0);
        match CACHE.load(core::sync::atomic::Ordering::Relaxed) {
            0 => { let v = $(std::arch::is_x86_feature_detected!($f))&&+; CACHE.store(1 + v as u8, core::sync::atomic::Ordering::Relaxed); v }
            c => c == 2,
        }
    }};
}
#[allow(unused_macros)]
macro_rules! has_arm {
    ($($f:tt),+) => {{
        static CACHE: core::sync::atomic::AtomicU8 = core::sync::atomic::AtomicU8::new(0);
        match CACHE.load(core::sync::atomic::Ordering::Relaxed) {
            0 => { let v = $(std::arch::is_aarch64_feature_detected!($f))&&+; CACHE.store(1 + v as u8, core::sync::atomic::Ordering::Relaxed); v }
            c => c == 2,
        }
    }};
}

// ----------------------------------------------------------------------------------------------------------------
// Plain Rust

/// Bit positions congruent to r modulo 5, up to bit 127.
const fn class_mask(r: u32) -> u128 {
    let mut m = 0u128;
    let mut i = r;
    while i < 128 {
        m |= 1 << i;
        i += 5;
    }
    m
}
const CLASS: [u128; 5] = [class_mask(0), class_mask(1), class_mask(2), class_mask(3), class_mask(4)];

/// The 128-bit carry-less product of two 64-bit words, with integer multiplications. Each operand is split into the
/// five classes of bit positions modulo 5. In the integer product of class r of a and class s of b, at most 13 terms
/// land on each position p of class r + s (mod 5), and they sum to less than 32, so no carry reaches the next
/// position of that class, five bits up; the product's bit p is therefore the parity of those terms. XOR over the
/// pairs (r, s) of each sum class, keeping only that class's bits, gives the carry-less product.
#[inline(always)]
fn clmul64_soft(a: u64, b: u64) -> u128 {
    let (mut x, mut y) = ([0u128; 5], [0u128; 5]);
    let mut r = 0;
    while r < 5 {
        x[r] = (a as u128) & CLASS[r];
        y[r] = (b as u128) & CLASS[r];
        r += 1;
    }
    let mut z = 0u128;
    let mut t = 0;
    while t < 5 {
        let mut acc = 0u128;
        let mut r = 0;
        while r < 5 {
            acc ^= (x[r] as u64 as u128) * (y[(t + 5 - r) % 5] as u64 as u128);
            r += 1;
        }
        z |= acc & CLASS[t];
        t += 1;
    }
    z
}

/// PCLMULQDQ on one 128-bit lane: the product of a's quadword IMM8[0] and b's quadword IMM8[4].
#[inline(always)]
fn clmul_lane_soft<const IMM8: i32>(a: __m128i, b: __m128i) -> __m128i {
    let (a, b): ([u64; 2], [u64; 2]) = (cast(a), cast(b));
    cast(clmul64_soft(a[(IMM8 & 1) as usize], b[((IMM8 >> 4) & 1) as usize]))
}

const LSB: u64 = 0x0101_0101_0101_0101;

/// Each byte that is 0 or 1 becomes 0x00 or 0xff (shifts only, so that it vectorizes without 64-bit multiplies).
#[inline(always)]
fn spread(bits: u64) -> u64 {
    (bits << 8).wrapping_sub(bits)
}

/// GF2P8MULB on eight bytes at once: products modulo x^8 + x^4 + x^3 + x + 1 (the AES polynomial).
#[inline(always)]
fn gfmul_q(mut a: u64, b: u64) -> u64 {
    let mut r = 0u64;
    let mut i = 0;
    while i < 8 {
        r ^= a & spread((b >> i) & LSB);
        let hi = (a >> 7) & LSB;
        a = ((a << 1) & !LSB) ^ (hi << 4) ^ (hi << 3) ^ (hi << 1) ^ hi; // times x, reduced by 0x1b
        i += 1;
    }
    r
}

/// Transposes an 8 x 8 bit matrix held with row r in byte r and column c in bit c.
#[inline(always)]
fn transpose8(mut x: u64) -> u64 {
    // Round k, s = 2^k: (r, c) trades with (r + s, c - s), 7s bits higher, where r & s == 0 and c & s != 0.
    const LOW_SIDE: [u64; 3] = [0x00aa00aa00aa00aa, 0x0000cccc0000cccc, 0x00000000f0f0f0f0];
    for (k, &low_side) in LOW_SIDE.iter().enumerate() {
        let unequal = (x ^ (x >> (7 << k))) & low_side;
        x ^= unequal | (unequal << (7 << k));
    }
    x
}

/// The columns of the matrix a as GF2P8AFFINEQB reads it (byte i of the result, bit j of byte x: output bit i is
/// the parity of byte 7 - i of a AND x): byte k of the result has bit i equal to bit k of byte 7 - i of a, so that
/// the product of a with a byte x is the XOR of the columns k for which bit k of x is set.
#[inline(always)]
fn columns(a: u64) -> u64 {
    transpose8(a.swap_bytes())
}

/// GF2P8AFFINEQB on one quadword: each byte of x times the matrix a, plus b.
#[inline(always)]
fn affine_q(x: u64, a: u64, b: u8) -> u64 {
    let t = columns(a);
    let mut r = (b as u64) * LSB;
    let mut k = 0;
    while k < 8 {
        let mut col = (t >> (8 * k)) & 0xff;
        col |= col << 8;
        col |= col << 16;
        col |= col << 32;
        r ^= col & spread((x >> k) & LSB);
        k += 1;
    }
    r
}

/// SubBytes on eight bytes: the inverse x^254 in GF(2^8) (0 stays 0), then the S-box's affine map, which is
/// GF2P8AFFINEQB with the matrix 0xF1E3C78F1F3E7CF8 and the constant 0x63.
#[inline(always)]
fn sub_q(x: u64) -> u64 {
    let x2 = gfmul_q(x, x);
    let x3 = gfmul_q(x2, x);
    let x6 = gfmul_q(x3, x3);
    let x12 = gfmul_q(x6, x6);
    let x15 = gfmul_q(x12, x3);
    let x30 = gfmul_q(x15, x15);
    let x60 = gfmul_q(x30, x30);
    let x120 = gfmul_q(x60, x60);
    let x240 = gfmul_q(x120, x120);
    let x252 = gfmul_q(x240, x12);
    let inv = gfmul_q(x252, x2);
    affine_q(inv, 0xF1E3_C78F_1F3E_7CF8, 0x63)
}

/// The AES state's byte 4c + r is row r of column c, as in FIPS 197.
#[inline(always)]
fn shift_rows(s: [u8; 16]) -> [u8; 16] {
    const P: [usize; 16] = [0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11];
    lanes!(u8; 16; |i| s[P[i]])
}

/// Each byte of v times x in GF(2^8).
#[inline(always)]
fn xtime4(v: u32) -> u32 {
    ((v << 1) & 0xFEFE_FEFE) ^ (((v >> 7) & 0x0101_0101) * 0x1b)
}
#[inline(always)]
fn mix_columns(s: [u8; 16]) -> [u8; 16] {
    let w: [u32; 4] = cast(s);
    let m = lanes!(u32; 4; |c| {
        let (a, r1, r2, r3) = (w[c], w[c].rotate_right(8), w[c].rotate_right(16), w[c].rotate_right(24));
        xtime4(a) ^ xtime4(r1) ^ r1 ^ r2 ^ r3
    });
    cast(m)
}

#[inline(always)]
fn sub_bytes(s: [u8; 16]) -> [u8; 16] {
    let q: [u64; 2] = cast(s);
    cast([sub_q(q[0]), sub_q(q[1])])
}

/// AESENC (LAST = false: ShiftRows, SubBytes, MixColumns, then XOR the key) or AESENCLAST (no MixColumns).
#[inline(always)]
fn aes_lane_soft<const LAST: bool>(a: __m128i, k: __m128i) -> __m128i {
    let s = sub_bytes(shift_rows(cast(a)));
    let s = if LAST { s } else { mix_columns(s) };
    let (s, k): ([u64; 2], [u64; 2]) = (cast(s), cast(k));
    cast([s[0] ^ k[0], s[1] ^ k[1]])
}

/// AESKEYGENASSIST: dwords SubWord(X1), RotWord(SubWord(X1)) ^ RCON, SubWord(X3), RotWord(SubWord(X3)) ^ RCON,
/// where Xi is dword i of a, RotWord rotates right by 8 bits and RCON is IMM8.
#[inline(always)]
fn keygen_soft<const IMM8: i32>(a: __m128i) -> __m128i {
    let s: [u32; 4] = cast(sub_bytes(cast(a)));
    let rcon = IMM8 as u8 as u32;
    cast([s[1], s[1].rotate_right(8) ^ rcon, s[3], s[3].rotate_right(8) ^ rcon])
}

// ----------------------------------------------------------------------------------------------------------------
// x86_64: functions compiled for the instructions. They are never inlined, and are called after a CPU check
// where the build lacks the instruction.

#[cfg(target_arch = "x86_64")]
mod x86hw {
    //! Not generic and not #[inline], so that each is compiled once, in this crate, with the target features
    //! of this crate's build, those it names and those they imply. A generic or #[inline] helper would be
    //! compiled again in a calling crate, with that crate's target features too (an AVX-512 build of a caller
    //! would put AVX-512 instructions into code that a baseline caller may then share).
    use super::{__m128i, __m256i};
    use core::arch::x86_64::*;

    /// # Safety
    /// The CPU must have PCLMULQDQ; the only callers check that at run time first.
    #[inline(never)]
    #[target_feature(enable = "pclmulqdq")]
    pub unsafe fn clmul(imm: i32, a: &mut [__m128i], b: &[__m128i]) {
        let mut i = 0;
        while i < a.len() {
            a[i] = match imm & 0x11 {
                0x00 => _mm_clmulepi64_si128::<0x00>(a[i], b[i]),
                0x01 => _mm_clmulepi64_si128::<0x01>(a[i], b[i]),
                0x10 => _mm_clmulepi64_si128::<0x10>(a[i], b[i]),
                _ => _mm_clmulepi64_si128::<0x11>(a[i], b[i]),
            };
            i += 1;
        }
    }
    /// # Safety
    /// The CPU must have VPCLMULQDQ, AVX and PCLMULQDQ (rustc's vpclmulqdq implies pclmulqdq); the only callers check
    /// all three at run time first.
    #[inline(never)]
    #[target_feature(enable = "vpclmulqdq,avx")]
    pub unsafe fn vclmul(imm: i32, a: &mut [__m256i], b: &[__m256i]) {
        let mut i = 0;
        while i < a.len() {
            a[i] = match imm & 0x11 {
                0x00 => _mm256_clmulepi64_epi128::<0x00>(a[i], b[i]),
                0x01 => _mm256_clmulepi64_epi128::<0x01>(a[i], b[i]),
                0x10 => _mm256_clmulepi64_epi128::<0x10>(a[i], b[i]),
                _ => _mm256_clmulepi64_epi128::<0x11>(a[i], b[i]),
            };
            i += 1;
        }
    }
    /// # Safety
    /// The CPU must have AES-NI; the only callers check that at run time first.
    #[inline(never)]
    #[target_feature(enable = "aes")]
    pub unsafe fn aes(last: bool, a: &mut [__m128i], k: &[__m128i]) {
        let mut i = 0;
        while i < a.len() {
            a[i] = if last { _mm_aesenclast_si128(a[i], k[i]) } else { _mm_aesenc_si128(a[i], k[i]) };
            i += 1;
        }
    }
    /// # Safety
    /// The CPU must have VAES, AVX2 and AES-NI (rustc's vaes implies avx2 and aes); the only callers check all three
    /// at run time first.
    #[inline(never)]
    #[target_feature(enable = "vaes,avx")]
    pub unsafe fn vaes(last: bool, a: &mut [__m256i], k: &[__m256i]) {
        let mut i = 0;
        while i < a.len() {
            a[i] = if last { _mm256_aesenclast_epi128(a[i], k[i]) } else { _mm256_aesenc_epi128(a[i], k[i]) };
            i += 1;
        }
    }
    /// AESKEYGENASSIST with the round constant 0; the caller XORs the constant into dwords 1 and 3.
    ///
    /// # Safety
    /// The CPU must have AES-NI; the only callers check that at run time first.
    #[inline(never)]
    #[target_feature(enable = "aes")]
    pub unsafe fn keygen0(a: __m128i) -> __m128i {
        _mm_aeskeygenassist_si128::<0>(a)
    }
    /// # Safety
    /// The CPU must have GFNI and AVX; the only callers check both at run time first.
    #[inline(never)]
    #[target_feature(enable = "gfni,avx")]
    pub unsafe fn gfmul(a: &mut [__m256i], b: &[__m256i]) {
        let mut i = 0;
        while i < a.len() {
            a[i] = _mm256_gf2p8mul_epi8(a[i], b[i]);
            i += 1;
        }
    }
    /// GF2P8AFFINEQB with the constant 0; the caller XORs the constant into every byte.
    ///
    /// # Safety
    /// The CPU must have GFNI and AVX; the only callers check both at run time first.
    #[inline(never)]
    #[target_feature(enable = "gfni,avx")]
    pub unsafe fn affine0(x: &mut [__m256i], a: &[__m256i]) {
        let mut i = 0;
        while i < x.len() {
            x[i] = _mm256_gf2p8affine_epi64_epi8::<0>(x[i], a[i]);
            i += 1;
        }
    }
}

// ----------------------------------------------------------------------------------------------------------------
// x86_64 with AVX2 and no GFNI: GF2P8AFFINEQB and GF2P8MULB on 32 bytes.

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod avx2 {
    use super::__m256i;
    use core::arch::x86_64::*;

    /// Per quadword of a, the columns (byte k = column k) as super::columns computes them.
    #[inline(always)]
    pub fn columns(a: __m256i) -> __m256i {
        #[allow(unused_unsafe)]
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe {
            let bswap = _mm256_setr_epi8(
                7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12,
                11, 10, 9, 8,
            );
            let mut x = _mm256_shuffle_epi8(a, bswap);
            let t = _mm256_and_si256(
                _mm256_xor_si256(x, _mm256_srli_epi64::<7>(x)),
                _mm256_set1_epi64x(0x00AA_00AA_00AA_00AA),
            );
            x = _mm256_xor_si256(x, _mm256_xor_si256(t, _mm256_slli_epi64::<7>(t)));
            let t = _mm256_and_si256(
                _mm256_xor_si256(x, _mm256_srli_epi64::<14>(x)),
                _mm256_set1_epi64x(0x0000_CCCC_0000_CCCC),
            );
            x = _mm256_xor_si256(x, _mm256_xor_si256(t, _mm256_slli_epi64::<14>(t)));
            let t = _mm256_and_si256(
                _mm256_xor_si256(x, _mm256_srli_epi64::<28>(x)),
                _mm256_set1_epi64x(0x0000_0000_F0F0_F0F0),
            );
            _mm256_xor_si256(x, _mm256_xor_si256(t, _mm256_slli_epi64::<28>(t)))
        }
    }

    /// The products of one matrix with every low nibble (lo) and every high nibble (hi), in both 128-bit lanes, for
    /// VPSHUFB: a holds that matrix in every quadword. The low lane gathers columns 0 to 3 and the high lane columns 4
    /// to 7 in one pass, and the two lanes are then copied across.
    #[inline(always)]
    pub fn nibble_tables(a: __m256i) -> (__m256i, __m256i) {
        let t = columns(a);
        // SAFETY: this module is compiled only when the build has AVX2 (which includes AVX), so every CPU it runs on
        // has these instructions.
        unsafe {
            let n = _mm256_setr_epi8(
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
                12, 13, 14, 15,
            );
            let mut tab = _mm256_setzero_si256();
            let mut k = 0i8;
            while k < 4 {
                let bit = _mm256_set1_epi8(1 << k);
                let has = _mm256_cmpeq_epi8(_mm256_and_si256(n, bit), bit);
                let idx = _mm256_set_m128i(_mm_set1_epi8(k + 4), _mm_set1_epi8(k));
                tab = _mm256_xor_si256(tab, _mm256_and_si256(has, _mm256_shuffle_epi8(t, idx)));
                k += 1;
            }
            (_mm256_permute2x128_si256::<0x00>(tab, tab), _mm256_permute2x128_si256::<0x11>(tab, tab))
        }
    }
    /// GF2P8AFFINEQB of x with the matrix whose nibble_tables are lo and hi.
    #[inline(always)]
    pub fn nibble_lookup<const B: i32>(x: __m256i, lo: __m256i, hi: __m256i) -> __m256i {
        // SAFETY: this module is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe {
            let m = _mm256_set1_epi8(0x0f);
            let p = _mm256_shuffle_epi8(lo, _mm256_and_si256(x, m));
            let q = _mm256_shuffle_epi8(hi, _mm256_and_si256(_mm256_srli_epi16::<4>(x), m));
            _mm256_xor_si256(_mm256_xor_si256(p, q), _mm256_set1_epi8(B as u8 as i8))
        }
    }
    /// Whether every quadword of both halves holds the same matrix.
    #[inline(always)]
    pub fn one_matrix(a: [__m256i; 2]) -> bool {
        // SAFETY: this module is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe {
            let k = _mm256_permute4x64_epi64::<0>(a[0]);
            let e = _mm256_and_si256(_mm256_cmpeq_epi64(a[0], k), _mm256_cmpeq_epi64(a[1], k));
            _mm256_movemask_epi8(e) == -1
        }
    }

    /// GF2P8AFFINEQB. When all four quadwords hold one matrix (as when a matrix is broadcast), two 16-entry tables
    /// (the products with every low and every high nibble) are built and the product takes two VPSHUFB; the tables
    /// depend only on the matrix, so the compiler hoists them out of a loop whose matrix does not change. Otherwise,
    /// for k from 7 down to 0, VPSHUFB spreads column k over its quadword and VPBLENDVB keeps it in the bytes whose
    /// bit k is set (shifted up to bit 7).
    #[inline(always)]
    pub fn affine<const B: i32>(x: __m256i, a: __m256i) -> __m256i {
        #[allow(unused_unsafe)]
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe {
            let t = columns(a);
            let mut acc = _mm256_set1_epi8(B as u8 as i8);
            // x = 0x8040201008040201 in every quadword (byte i = 1 << i) selects column i for byte i, so the product is
            // the columns themselves: an 8 by 8 bit transpose, which is a common use. The reversed constant
            // (byte i = 1 << (7 - i)) selects the columns in reverse byte order.
            if _mm256_movemask_epi8(_mm256_cmpeq_epi64(
                x,
                _mm256_set1_epi64x(0x8040_2010_0804_0201u64 as i64),
            )) == -1
            {
                return _mm256_xor_si256(acc, t);
            }
            if _mm256_movemask_epi8(_mm256_cmpeq_epi64(x, _mm256_set1_epi64x(0x0102_0408_1020_4080))) == -1 {
                let rev = _mm256_setr_epi8(
                    7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13,
                    12, 11, 10, 9, 8,
                );
                return _mm256_xor_si256(acc, _mm256_shuffle_epi8(t, rev));
            }
            let k0 = _mm256_permute4x64_epi64::<0>(a);
            if _mm256_movemask_epi8(_mm256_cmpeq_epi64(a, k0)) == -1 {
                let (lo, hi) = nibble_tables(a);
                nibble_lookup::<B>(x, lo, hi)
            } else {
                let zero = _mm256_setzero_si256();
                let mut s = x;
                let mut k = 8i8;
                while k > 0 {
                    k -= 1;
                    let (p, q) = (k, k + 8); // byte k of each quadword, spread over that quadword
                    let idx = _mm256_setr_epi8(
                        p, p, p, p, p, p, p, p, q, q, q, q, q, q, q, q, p, p, p, p, p, p, p, p, q, q, q, q,
                        q, q, q, q,
                    );
                    acc = _mm256_xor_si256(acc, _mm256_blendv_epi8(zero, _mm256_shuffle_epi8(t, idx), s));
                    s = _mm256_slli_epi16::<1>(s);
                }
                acc
            }
        }
    }

    /// GF2P8MULB by Horner's rule over the bits of b, high to low: r = r * x + (bit i of b) a, where VPBLENDVB
    /// selects a by the bit shifted up to bit 7, and r * x doubles each byte and adds 0x1b where its top bit was set.
    #[inline(always)]
    pub fn gfmul(a: __m256i, b: __m256i) -> __m256i {
        #[allow(unused_unsafe)]
        // SAFETY: this path is compiled only when the build has AVX2, so every CPU it runs on has these instructions.
        unsafe {
            let (zero, poly) = (_mm256_setzero_si256(), _mm256_set1_epi8(0x1b));
            let mut r = _mm256_blendv_epi8(zero, a, b);
            let mut s = b;
            let mut i = 0;
            while i < 7 {
                let carry = _mm256_and_si256(_mm256_cmpgt_epi8(zero, r), poly);
                r = _mm256_xor_si256(_mm256_add_epi8(r, r), carry);
                s = _mm256_slli_epi16::<1>(s);
                r = _mm256_xor_si256(r, _mm256_blendv_epi8(zero, a, s));
                i += 1;
            }
            r
        }
    }
}

// ----------------------------------------------------------------------------------------------------------------
// aarch64: PMULL and the AES instructions, under the target feature aes.

#[cfg(target_arch = "aarch64")]
mod armhw {
    //! Not generic and not #[inline], for the reason given in x86hw.
    use super::{__m128i, cast};
    use core::arch::aarch64::*;

    /// # Safety
    /// The CPU must have AES and PMULL (rustc's aes feature enables both, and std detects them separately); the only
    /// callers check both at run time first.
    #[inline(never)]
    #[target_feature(enable = "aes")]
    pub unsafe fn clmul(imm: i32, a: &mut [__m128i], b: &[__m128i]) {
        let mut i = 0;
        while i < a.len() {
            let (x, y): ([u64; 2], [u64; 2]) = (cast(a[i]), cast(b[i]));
            a[i] = cast(vmull_p64(x[(imm & 1) as usize], y[((imm >> 4) & 1) as usize]));
            i += 1;
        }
    }
    /// x86's AESENC is ShiftRows, SubBytes, MixColumns, XOR key; AESE XORs its key first, so AESE with a zero key,
    /// then AESMC, then XOR gives it.
    ///
    /// # Safety
    /// The CPU must have AES and PMULL (see clmul); the only callers check both at run time first.
    #[inline(never)]
    #[target_feature(enable = "aes")]
    pub unsafe fn aes(last: bool, a: &mut [__m128i], k: &[__m128i]) {
        let mut i = 0;
        while i < a.len() {
            let s = vaeseq_u8(cast(a[i]), vdupq_n_u8(0));
            let s = if last { s } else { vaesmcq_u8(s) };
            a[i] = cast(veorq_u8(s, cast(k[i])));
            i += 1;
        }
    }
    /// AESE with a zero key gives SubBytes(ShiftRows(a)), which moves byte 4c + r to 4(c - r) + r; the table gathers
    /// the substituted bytes of dwords 1 and 3 back into place and rotates them. The round constant is 0; the caller
    /// XORs it into dwords 1 and 3.
    ///
    /// # Safety
    /// The CPU must have AES and PMULL (see clmul); the only callers check both at run time first.
    #[inline(never)]
    #[target_feature(enable = "aes")]
    pub unsafe fn keygen0(a: __m128i) -> __m128i {
        const IDX: [u8; 16] = [4, 1, 14, 11, 1, 14, 11, 4, 12, 9, 6, 3, 9, 6, 3, 12];
        let s = vaeseq_u8(cast(a), vdupq_n_u8(0));
        cast(vqtbl1q_u8(s, cast(IDX)))
    }
}

// ----------------------------------------------------------------------------------------------------------------
// Selection. Where the build has an instruction, it is called directly (core::arch's intrinsics are inlined into a
// caller that has the feature); the #[target_feature] helpers above serve only the run-time dispatch, where a call
// is unavoidable.

/// PCLMULQDQ on N 128-bit lanes.
#[inline(always)]
fn clmul_lanes<const IMM8: i32, const N: usize>(a: [__m128i; N], b: [__m128i; N]) -> [__m128i; N] {
    #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
    {
        let mut r = a;
        let mut i = 0;
        while i < N {
            // SAFETY: this path is compiled only when the build has PCLMULQDQ, so every CPU it runs on has these instructions.
            r[i] = unsafe { core::arch::x86_64::_mm_clmulepi64_si128::<IMM8>(a[i], b[i]) };
            i += 1;
        }
        r
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        let mut r = a;
        let mut i = 0;
        while i < N {
            let (x, y): ([u64; 2], [u64; 2]) = (cast(a[i]), cast(b[i]));
            // SAFETY: this path is compiled only for aarch64 with the target feature aes in the build (it provides PMULL, AESE and AESMC); NEON is part of every aarch64 target.
            r[i] = cast(unsafe {
                core::arch::aarch64::vmull_p64(x[(IMM8 & 1) as usize], y[((IMM8 >> 4) & 1) as usize])
            });
            i += 1;
        }
        r
    }
    #[cfg(not(any(
        all(target_arch = "x86_64", target_feature = "pclmulqdq"),
        all(target_arch = "aarch64", target_feature = "aes")
    )))]
    {
        let mut r = a;
        #[cfg(target_arch = "x86_64")]
        if has!("pclmulqdq") {
            // SAFETY: the run-time check in the condition above found PCLMULQDQ on this CPU, which are the features that this helper's #[target_feature(enable = "pclmulqdq")] names.
            unsafe { x86hw::clmul(IMM8, &mut r, &b) };
            return r;
        }
        #[cfg(target_arch = "aarch64")]
        if has_arm!("aes", "pmull") {
            // SAFETY: the run-time check in the condition above found AES and PMULL on this CPU, which are the features that this helper's #[target_feature(enable = "aes")] names.
            unsafe { armhw::clmul(IMM8, &mut r, &b) };
            return r;
        }
        clmul_soft_lanes(IMM8, &mut r, &b);
        r
    }
}

// The plain Rust fallbacks are kept out of line, so that a call site carries a call and not the whole
// emulation: inlined at every carry-less product or AES round, they made large kernels several times bigger.
// All but the two for GF(2^8) are also cold. They are not generic, so each is compiled once, in this crate,
// with this crate's target features: a generic instance made in a calling crate built with more features
// (an AVX-512 build, say) could be shared with code that runs on CPUs without them.
#[cold]
#[inline(never)]
fn clmul_soft_lanes(imm: i32, a: &mut [__m128i], b: &[__m128i]) {
    let mut i = 0;
    while i < a.len() {
        let (p, q): ([u64; 2], [u64; 2]) = (cast(a[i]), cast(b[i]));
        a[i] = cast(clmul64_soft(p[(imm & 1) as usize], q[((imm >> 4) & 1) as usize]));
        i += 1;
    }
}
#[cold]
#[inline(never)]
fn aes_soft_lanes(last: bool, a: &mut [__m128i], k: &[__m128i]) {
    let mut i = 0;
    while i < a.len() {
        a[i] = if last { aes_lane_soft::<true>(a[i], k[i]) } else { aes_lane_soft::<false>(a[i], k[i]) };
        i += 1;
    }
}
/// AESKEYGENASSIST's round constant, XORed into dwords 1 and 3 of a result computed with the constant 0.
#[inline(always)]
fn with_rcon(imm: i32, v: __m128i) -> __m128i {
    let (s, r): ([u32; 4], u32) = (cast(v), imm as u8 as u32);
    cast([s[0], s[1] ^ r, s[2], s[3] ^ r])
}
#[cold]
#[inline(never)]
fn keygen_soft_outlined(imm: i32, a: __m128i) -> __m128i {
    with_rcon(imm, keygen_soft::<0>(a))
}
/// GF2P8AFFINEQB on AVX2. Inlined, unlike the plain fallbacks: it is the main path on AVX2 CPUs without GFNI, and
/// inlined into a loop whose matrix does not change, its matrix work (columns, nibble tables) moves out of the loop.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline(always)]
fn affine_avx2<const B: i32>(x: __m512i, a: __m512i) -> __m512i {
    let (x, a): ([__m256i; 2], [__m256i; 2]) = (cast(x), cast(a));
    // One matrix in all eight quadwords (a broadcast matrix, the commonest case in practice): its two nibble tables
    // are built once for both halves.
    if avx2::one_matrix(a) {
        let (lo, hi) = avx2::nibble_tables(a[0]);
        return cast([avx2::nibble_lookup::<B>(x[0], lo, hi), avx2::nibble_lookup::<B>(x[1], lo, hi)]);
    }
    cast([avx2::affine::<B>(x[0], a[0]), avx2::affine::<B>(x[1], a[1])])
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline(always)]
fn gfmul_avx2(a: __m512i, b: __m512i) -> __m512i {
    let (a, b): ([__m256i; 2], [__m256i; 2]) = (cast(a), cast(b));
    cast([avx2::gfmul(a[0], b[0]), avx2::gfmul(a[1], b[1])])
}
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
#[inline(never)]
fn affine_plain(b: u8, x: __m512i, a: __m512i) -> __m512i {
    let (x, a): ([u64; 8], [u64; 8]) = (cast(x), cast(a));
    cast(lanes!(u64; 8; |j| affine_q(x[j], a[j], b)))
}
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
#[inline(never)]
fn gfmul_plain(a: __m512i, b: __m512i) -> __m512i {
    let (a, b): ([u64; 8], [u64; 8]) = (cast(a), cast(b));
    cast(lanes!(u64; 8; |j| gfmul_q(a[j], b[j])))
}

/// True when the build lacks 256-bit VPCLMULQDQ and PCLMULQDQ but the CPU has VPCLMULQDQ, with AVX and PCLMULQDQ,
/// which rustc's vpclmulqdq implies (the run-time path).
#[inline(always)]
fn dispatch_vpclmul() -> bool {
    #[cfg(all(
        target_arch = "x86_64",
        not(all(target_feature = "vpclmulqdq", target_feature = "avx")),
        not(target_feature = "pclmulqdq")
    ))]
    {
        has!("vpclmulqdq", "avx", "pclmulqdq")
    }
    #[cfg(not(all(
        target_arch = "x86_64",
        not(all(target_feature = "vpclmulqdq", target_feature = "avx")),
        not(target_feature = "pclmulqdq")
    )))]
    {
        false
    }
}

#[inline(always)]
pub fn _mm_clmulepi64_si128<const IMM8: i32>(a: __m128i, b: __m128i) -> __m128i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    clmul_lanes::<IMM8, 1>([a], [b])[0]
}

#[inline(always)]
pub fn _mm512_clmulepi64_epi128<const IMM8: i32>(a: __m512i, b: __m512i) -> __m512i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    #[cfg(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx"))]
    {
        use core::arch::x86_64::_mm256_clmulepi64_epi128;
        let (x, y): ([__m256i; 2], [__m256i; 2]) = (cast(a), cast(b));
        // SAFETY: this path is compiled only when the build has VPCLMULQDQ and AVX, so every CPU it runs on has these instructions.
        cast(unsafe {
            [_mm256_clmulepi64_epi128::<IMM8>(x[0], y[0]), _mm256_clmulepi64_epi128::<IMM8>(x[1], y[1])]
        })
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "vpclmulqdq", target_feature = "avx")))]
    {
        #[cfg(target_arch = "x86_64")]
        if dispatch_vpclmul() {
            let (mut r, y): ([__m256i; 2], [__m256i; 2]) = (cast(a), cast(b));
            // SAFETY: dispatch_vpclmul() found VPCLMULQDQ, AVX and PCLMULQDQ on this CPU at run time, which are the features that this helper's #[target_feature(enable = "vpclmulqdq,avx")] names. (vpclmulqdq implies pclmulqdq).
            unsafe { x86hw::vclmul(IMM8, &mut r, &y) };
            return cast(r);
        }
        cast(clmul_lanes::<IMM8, 4>(cast(a), cast(b)))
    }
}

#[inline(always)]
pub fn _mm512_gf2p8affine_epi64_epi8<const B: i32>(x: __m512i, a: __m512i) -> __m512i {
    const { assert!(B >= 0 && B <= 255) };
    #[cfg(all(target_arch = "x86_64", target_feature = "gfni", target_feature = "avx"))]
    {
        use core::arch::x86_64::_mm256_gf2p8affine_epi64_epi8;
        let (x, a): ([__m256i; 2], [__m256i; 2]) = (cast(x), cast(a));
        // SAFETY: this path is compiled only when the build has GFNI and AVX, so every CPU it runs on has these instructions.
        cast(unsafe {
            [_mm256_gf2p8affine_epi64_epi8::<B>(x[0], a[0]), _mm256_gf2p8affine_epi64_epi8::<B>(x[1], a[1])]
        })
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "gfni", target_feature = "avx")))]
    {
        #[cfg(target_arch = "x86_64")]
        if has!("gfni", "avx") {
            let (mut r, m): ([__m256i; 2], [__m256i; 2]) = (cast(x), cast(a));
            // SAFETY: the run-time check in the condition above found GFNI and AVX on this CPU, which are the features that this helper's #[target_feature(enable = "gfni,avx")] names.
            unsafe { x86hw::affine0(&mut r, &m) };
            let q: [u64; 8] = cast(r);
            return cast(lanes!(u64; 8; |j| q[j] ^ ((B as u8 as u64) * LSB)));
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            affine_avx2::<B>(x, a)
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            affine_plain(B as u8, x, a)
        }
    }
}

#[inline(always)]
pub fn _mm512_gf2p8mul_epi8(a: __m512i, b: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "gfni", target_feature = "avx"))]
    {
        use core::arch::x86_64::_mm256_gf2p8mul_epi8;
        let (a, b): ([__m256i; 2], [__m256i; 2]) = (cast(a), cast(b));
        // SAFETY: this path is compiled only when the build has GFNI and AVX, so every CPU it runs on has these instructions.
        cast(unsafe { [_mm256_gf2p8mul_epi8(a[0], b[0]), _mm256_gf2p8mul_epi8(a[1], b[1])] })
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "gfni", target_feature = "avx")))]
    {
        #[cfg(target_arch = "x86_64")]
        if has!("gfni", "avx") {
            let (mut r, y): ([__m256i; 2], [__m256i; 2]) = (cast(a), cast(b));
            // SAFETY: the run-time check in the condition above found GFNI and AVX on this CPU, which are the features that this helper's #[target_feature(enable = "gfni,avx")] names.
            unsafe { x86hw::gfmul(&mut r, &y) };
            return cast(r);
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            gfmul_avx2(a, b)
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            gfmul_plain(a, b)
        }
    }
}

/// AESENC or AESENCLAST on N 128-bit lanes.
#[inline(always)]
fn aes_lanes<const LAST: bool, const N: usize>(a: [__m128i; N], k: [__m128i; N]) -> [__m128i; N] {
    #[cfg(all(target_arch = "x86_64", target_feature = "aes"))]
    {
        use core::arch::x86_64::{_mm_aesenc_si128, _mm_aesenclast_si128};
        let mut r = a;
        let mut i = 0;
        while i < N {
            // SAFETY: this path is compiled only when the build has AES-NI, so every CPU it runs on has these instructions.
            r[i] =
                unsafe { if LAST { _mm_aesenclast_si128(a[i], k[i]) } else { _mm_aesenc_si128(a[i], k[i]) } };
            i += 1;
        }
        r
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        use core::arch::aarch64::*;
        let mut r = a;
        let mut i = 0;
        while i < N {
            // SAFETY: this path is compiled only for aarch64 with the target feature aes in the build (it provides PMULL, AESE and AESMC); NEON is part of every aarch64 target.
            r[i] = unsafe {
                let s = vaeseq_u8(cast(a[i]), vdupq_n_u8(0));
                let s = if LAST { s } else { vaesmcq_u8(s) };
                cast(veorq_u8(s, cast(k[i])))
            };
            i += 1;
        }
        r
    }
    #[cfg(not(any(
        all(target_arch = "x86_64", target_feature = "aes"),
        all(target_arch = "aarch64", target_feature = "aes")
    )))]
    {
        let mut r = a;
        #[cfg(target_arch = "x86_64")]
        if has!("aes") {
            // SAFETY: the run-time check in the condition above found AES-NI on this CPU, which are the features that this helper's #[target_feature(enable = "aes")] names.
            unsafe { x86hw::aes(LAST, &mut r, &k) };
            return r;
        }
        #[cfg(target_arch = "aarch64")]
        if has_arm!("aes", "pmull") {
            // SAFETY: the run-time check in the condition above found AES and PMULL on this CPU, which are the features that this helper's #[target_feature(enable = "aes")] names.
            unsafe { armhw::aes(LAST, &mut r, &k) };
            return r;
        }
        aes_soft_lanes(LAST, &mut r, &k);
        r
    }
}

/// AES rounds on four lanes: VAES on 256 bits where the build has it, or where the build has no AES-NI and the CPU
/// has VAES; else lane by lane.
#[inline(always)]
fn aes_4lanes<const LAST: bool>(a: __m512i, k: __m512i) -> __m512i {
    #[cfg(all(target_arch = "x86_64", target_feature = "vaes", target_feature = "avx"))]
    {
        use core::arch::x86_64::{_mm256_aesenc_epi128, _mm256_aesenclast_epi128};
        let (x, y): ([__m256i; 2], [__m256i; 2]) = (cast(a), cast(k));
        // SAFETY: this path is compiled only when the build has VAES and AVX, so every CPU it runs on has these instructions.
        cast(unsafe {
            if LAST {
                [_mm256_aesenclast_epi128(x[0], y[0]), _mm256_aesenclast_epi128(x[1], y[1])]
            } else {
                [_mm256_aesenc_epi128(x[0], y[0]), _mm256_aesenc_epi128(x[1], y[1])]
            }
        })
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "vaes", target_feature = "avx")))]
    {
        #[cfg(all(target_arch = "x86_64", not(target_feature = "aes")))]
        if has!("vaes", "avx2", "aes") {
            let (mut r, y): ([__m256i; 2], [__m256i; 2]) = (cast(a), cast(k));
            // SAFETY: the run-time check in the condition above found VAES, AVX2 and AES-NI on this CPU, which are the features that this helper's #[target_feature(enable = "vaes,avx")] names. (vaes implies avx2 and aes).
            unsafe { x86hw::vaes(LAST, &mut r, &y) };
            return cast(r);
        }
        cast(aes_lanes::<LAST, 4>(cast(a), cast(k)))
    }
}

#[inline(always)]
pub fn _mm512_aesenc_epi128(a: __m512i, round_key: __m512i) -> __m512i {
    aes_4lanes::<false>(a, round_key)
}
#[inline(always)]
pub fn _mm512_aesenclast_epi128(a: __m512i, round_key: __m512i) -> __m512i {
    aes_4lanes::<true>(a, round_key)
}

#[inline(always)]
pub fn _mm_aeskeygenassist_si128<const IMM8: i32>(a: __m128i) -> __m128i {
    const { assert!(IMM8 >= 0 && IMM8 <= 255) };
    #[cfg(all(target_arch = "x86_64", target_feature = "aes"))]
    {
        // SAFETY: this path is compiled only when the build has AES-NI, so every CPU it runs on has these instructions.
        unsafe { core::arch::x86_64::_mm_aeskeygenassist_si128::<IMM8>(a) }
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        // As with_rcon(IMM8, armhw::keygen0(a)), inline.
        use core::arch::aarch64::*;
        const IDX: [u8; 16] = [4, 1, 14, 11, 1, 14, 11, 4, 12, 9, 6, 3, 9, 6, 3, 12];
        let rcon: [u32; 4] = [0, IMM8 as u8 as u32, 0, IMM8 as u8 as u32];
        // SAFETY: this path is compiled only for aarch64 with the target feature aes in the build (it provides PMULL, AESE and AESMC); NEON is part of every aarch64 target.
        unsafe { cast(veorq_u8(vqtbl1q_u8(vaeseq_u8(cast(a), vdupq_n_u8(0)), cast(IDX)), cast(rcon))) }
    }
    #[cfg(not(any(
        all(target_arch = "x86_64", target_feature = "aes"),
        all(target_arch = "aarch64", target_feature = "aes")
    )))]
    {
        #[cfg(target_arch = "x86_64")]
        if has!("aes") {
            // SAFETY: the run-time check in the condition above found AES-NI on this CPU, which are the features that this helper's #[target_feature(enable = "aes")] names.
            return with_rcon(IMM8, unsafe { x86hw::keygen0(a) });
        }
        #[cfg(target_arch = "aarch64")]
        if has_arm!("aes", "pmull") {
            // SAFETY: the run-time check in the condition above found AES and PMULL on this CPU, which are the features that this helper's #[target_feature(enable = "aes")] names.
            return with_rcon(IMM8, unsafe { armhw::keygen0(a) });
        }
        keygen_soft_outlined(IMM8, a)
    }
}

#[cfg(test)]
mod tests {
    //! The plain, run-time and AVX2 paths called directly: the plain ones against bitwise references and a
    //! FIPS 197 known answer, the others against the plain ones where this CPU or build has them. Branches
    //! for instructions in the build are not called here; tests/vectors.rs runs those that a build selects. A
    //! hardware path that this CPU lacks cannot run here; its test says so on stderr and passes.
    use super::*;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
        /// Random words mixed with edge values.
        fn word(&mut self) -> u64 {
            match self.next() % 8 {
                0 => 0,
                1 => !0,
                2 => 1 << 63,
                3 => 1,
                4 => self.next() & 0xff,
                5 => 0x8040_2010_0804_0201,
                _ => self.next(),
            }
        }
        fn m128(&mut self) -> __m128i {
            cast([self.word(), self.word()])
        }
    }
    const N: usize = 3000;

    fn clmul_ref(a: u64, b: u64) -> u128 {
        let mut r = 0u128;
        for i in 0..64 {
            if b >> i & 1 == 1 {
                r ^= (a as u128) << i;
            }
        }
        r
    }
    fn gfmul_ref(mut a: u8, mut b: u8) -> u8 {
        let mut r = 0u8;
        while b != 0 {
            if b & 1 == 1 {
                r ^= a;
            }
            let hi = a & 0x80;
            a <<= 1;
            if hi != 0 {
                a ^= 0x1b;
            }
            b >>= 1;
        }
        r
    }
    /// Output bit i is the parity of byte 7 - i of the matrix AND x, then XOR b (Intel's definition).
    fn affine_ref(x: u8, a: u64, b: u8) -> u8 {
        let mut r = 0u8;
        for i in 0..8 {
            let row = (a >> (8 * (7 - i))) as u8;
            r |= (((row & x).count_ones() & 1) as u8) << i;
        }
        r ^ b
    }
    fn bytes8(x: u64) -> [u8; 8] {
        x.to_le_bytes()
    }

    #[test]
    fn plain_clmul_matches_the_definition() {
        let mut g = Rng(1);
        for _ in 0..N {
            for imm in [0x00, 0x01, 0x10, 0x11, 0xee] {
                let (a, b): ([__m128i; 3], [__m128i; 3]) =
                    ([g.m128(), g.m128(), g.m128()], [g.m128(), g.m128(), g.m128()]);
                let mut r = a;
                clmul_soft_lanes(imm, &mut r, &b);
                for i in 0..3 {
                    let (x, y): ([u64; 2], [u64; 2]) = (cast(a[i]), cast(b[i]));
                    let want = clmul_ref(x[(imm & 1) as usize], y[((imm >> 4) & 1) as usize]);
                    assert_eq!(cast::<__m128i, u128>(r[i]), want, "imm {imm:#x} lane {i}");
                }
            }
        }
    }
    #[test]
    fn plain_gf2p8_matches_the_definition() {
        let mut g = Rng(2);
        for _ in 0..N {
            let (x, a, y, b) = (g.word(), g.word(), g.word(), g.next() as u8);
            let (xa, ya, ra, rm) = (bytes8(x), bytes8(y), bytes8(affine_q(x, a, b)), bytes8(gfmul_q(x, y)));
            for j in 0..8 {
                assert_eq!(ra[j], affine_ref(xa[j], a, b), "affine x {x:#x} a {a:#x} b {b:#x}");
                assert_eq!(rm[j], gfmul_ref(xa[j], ya[j]), "mul x {x:#x} y {y:#x}");
            }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        for _ in 0..N / 8 {
            let (x, a, y): ([u64; 8], [u64; 8], [u64; 8]) = (
                core::array::from_fn(|_| g.word()),
                core::array::from_fn(|_| g.word()),
                core::array::from_fn(|_| g.word()),
            );
            let b = g.next() as u8;
            let (ra, rm): ([u64; 8], [u64; 8]) =
                (cast(affine_plain(b, cast(x), cast(a))), cast(gfmul_plain(cast(x), cast(y))));
            for j in 0..8 {
                assert_eq!(ra[j], affine_q(x[j], a[j], b));
                assert_eq!(rm[j], gfmul_q(x[j], y[j]));
            }
        }
    }

    /// AES-128 encryption with AESENC-style rounds and AESKEYGENASSIST-style key expansion, from the given functions.
    fn aes128(
        key: [u8; 16],
        pt: [u8; 16],
        round: &dyn Fn(bool, __m128i, __m128i) -> __m128i,
        keygen: &dyn Fn(i32, __m128i) -> __m128i,
    ) -> [u8; 16] {
        const RCON: [i32; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];
        let mut k: [u32; 4] = cast(key);
        let mut s: [u32; 4] = cast(pt);
        for (w, x) in s.iter_mut().zip(k) {
            *w ^= x;
        }
        for (r, rc) in RCON.iter().enumerate() {
            let t: [u32; 4] = cast(keygen(*rc, cast(k)));
            k[0] ^= t[3];
            k[1] ^= k[0];
            k[2] ^= k[1];
            k[3] ^= k[2];
            s = cast(round(r == 9, cast(s), cast(k)));
        }
        cast(s)
    }
    const FIPS197_KEY: [u8; 16] =
        [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f];
    const FIPS197_PT: [u8; 16] =
        [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff];
    const FIPS197_CT: [u8; 16] =
        [0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a];

    #[test]
    fn plain_aes_gives_the_fips197_answer() {
        let round = |last: bool, s: __m128i, k: __m128i| {
            let mut r = [s];
            aes_soft_lanes(last, &mut r, &[k]);
            r[0]
        };
        assert_eq!(aes128(FIPS197_KEY, FIPS197_PT, &round, &keygen_soft_outlined), FIPS197_CT);
    }

    #[cfg(target_arch = "x86_64")]
    fn cpu(fs: &[&str]) -> bool {
        let ok = fs.iter().all(|f| match *f {
            "pclmulqdq" => std::arch::is_x86_feature_detected!("pclmulqdq"),
            "aes" => std::arch::is_x86_feature_detected!("aes"),
            "avx" => std::arch::is_x86_feature_detected!("avx"),
            "avx2" => std::arch::is_x86_feature_detected!("avx2"),
            "vpclmulqdq" => std::arch::is_x86_feature_detected!("vpclmulqdq"),
            "vaes" => std::arch::is_x86_feature_detected!("vaes"),
            "gfni" => std::arch::is_x86_feature_detected!("gfni"),
            _ => unreachable!(),
        });
        if !ok {
            eprintln!("this CPU lacks one of {fs:?}: the path that needs them cannot run here");
        }
        ok
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn x86_clmul_paths_match_the_plain_one() {
        let mut g = Rng(3);
        if cpu(&["pclmulqdq"]) {
            for _ in 0..N {
                for imm in [0x00, 0x01, 0x10, 0x11] {
                    for n in [1usize, 2, 4] {
                        let a: Vec<__m128i> = (0..n).map(|_| g.m128()).collect();
                        let b: Vec<__m128i> = (0..n).map(|_| g.m128()).collect();
                        let (mut h, mut p) = (a.clone(), a.clone());
                        // SAFETY: cpu() found PCLMULQDQ on this CPU.
                        unsafe { x86hw::clmul(imm, &mut h, &b) };
                        clmul_soft_lanes(imm, &mut p, &b);
                        assert_eq!(
                            h.iter().map(|v| cast::<__m128i, u128>(*v)).collect::<Vec<_>>(),
                            p.iter().map(|v| cast::<__m128i, u128>(*v)).collect::<Vec<_>>(),
                            "imm {imm:#x} lanes {n}"
                        );
                    }
                }
            }
        }
        if cpu(&["vpclmulqdq", "avx", "pclmulqdq"]) {
            for _ in 0..N {
                for imm in [0x00, 0x01, 0x10, 0x11] {
                    for n in [1usize, 2] {
                        let a: Vec<__m128i> = (0..2 * n).map(|_| g.m128()).collect();
                        let b: Vec<__m128i> = (0..2 * n).map(|_| g.m128()).collect();
                        let (mut h, mut p): (Vec<__m256i>, Vec<__m128i>) =
                            ((0..n).map(|i| cast([a[2 * i], a[2 * i + 1]])).collect(), a.clone());
                        let bw: Vec<__m256i> = (0..n).map(|i| cast([b[2 * i], b[2 * i + 1]])).collect();
                        // SAFETY: cpu() found VPCLMULQDQ, AVX and PCLMULQDQ on this CPU.
                        unsafe { x86hw::vclmul(imm, &mut h, &bw) };
                        clmul_soft_lanes(imm, &mut p, &b);
                        for i in 0..n {
                            assert_eq!(
                                cast::<__m256i, [u128; 2]>(h[i]),
                                [cast(p[2 * i]), cast(p[2 * i + 1])],
                                "imm {imm:#x}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn x86_aes_paths_match_the_plain_ones() {
        let mut g = Rng(4);
        if cpu(&["aes"]) {
            for _ in 0..N {
                for last in [false, true] {
                    for n in [1usize, 4] {
                        let a: Vec<__m128i> = (0..n).map(|_| g.m128()).collect();
                        let k: Vec<__m128i> = (0..n).map(|_| g.m128()).collect();
                        let (mut h, mut p) = (a.clone(), a.clone());
                        // SAFETY: cpu() found AES-NI on this CPU.
                        unsafe { x86hw::aes(last, &mut h, &k) };
                        aes_soft_lanes(last, &mut p, &k);
                        assert_eq!(
                            h.iter().map(|v| cast::<__m128i, u128>(*v)).collect::<Vec<_>>(),
                            p.iter().map(|v| cast::<__m128i, u128>(*v)).collect::<Vec<_>>(),
                            "last {last} lanes {n}"
                        );
                    }
                }
                let (a, imm) = (g.m128(), (g.next() & 0xff) as i32);
                // SAFETY: cpu() found AES-NI on this CPU.
                let h = with_rcon(imm, unsafe { x86hw::keygen0(a) });
                assert_eq!(
                    cast::<__m128i, u128>(h),
                    cast::<__m128i, u128>(keygen_soft_outlined(imm, a)),
                    "keygen imm {imm:#x}"
                );
            }
            let round = |last: bool, s: __m128i, k: __m128i| {
                let mut r = [s];
                // SAFETY: cpu() found AES-NI on this CPU.
                unsafe { x86hw::aes(last, &mut r, &[k]) };
                r[0]
            };
            // SAFETY: cpu() found AES-NI on this CPU.
            let keygen = |imm: i32, a: __m128i| with_rcon(imm, unsafe { x86hw::keygen0(a) });
            assert_eq!(aes128(FIPS197_KEY, FIPS197_PT, &round, &keygen), FIPS197_CT);
        }
        if cpu(&["vaes", "avx2", "aes"]) {
            for _ in 0..N {
                for last in [false, true] {
                    for n in [1usize, 2] {
                        let a: Vec<__m128i> = (0..2 * n).map(|_| g.m128()).collect();
                        let k: Vec<__m128i> = (0..2 * n).map(|_| g.m128()).collect();
                        let (mut h, mut p): (Vec<__m256i>, Vec<__m128i>) =
                            ((0..n).map(|i| cast([a[2 * i], a[2 * i + 1]])).collect(), a.clone());
                        let kw: Vec<__m256i> = (0..n).map(|i| cast([k[2 * i], k[2 * i + 1]])).collect();
                        // SAFETY: cpu() found VAES, AVX2 and AES-NI on this CPU.
                        unsafe { x86hw::vaes(last, &mut h, &kw) };
                        aes_soft_lanes(last, &mut p, &k);
                        for i in 0..n {
                            assert_eq!(
                                cast::<__m256i, [u128; 2]>(h[i]),
                                [cast(p[2 * i]), cast(p[2 * i + 1])],
                                "last {last}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn x86_gfni_paths_match_the_plain_ones() {
        let mut g = Rng(5);
        if !cpu(&["gfni", "avx"]) {
            return;
        }
        for _ in 0..N {
            let (x, a, y): ([u64; 4], [u64; 4], [u64; 4]) = (
                core::array::from_fn(|_| g.word()),
                core::array::from_fn(|_| g.word()),
                core::array::from_fn(|_| g.word()),
            );
            let (mut h, mut m) = ([cast::<[u64; 4], __m256i>(x)], [cast::<[u64; 4], __m256i>(x)]);
            // SAFETY: cpu() found GFNI and AVX on this CPU.
            unsafe { x86hw::affine0(&mut h, &[cast(a)]) };
            // SAFETY: cpu() found GFNI and AVX on this CPU.
            unsafe { x86hw::gfmul(&mut m, &[cast(y)]) };
            let (h, m): ([u64; 4], [u64; 4]) = (cast(h[0]), cast(m[0]));
            for j in 0..4 {
                assert_eq!(h[j], affine_q(x[j], a[j], 0), "affine x {:#x} a {:#x}", x[j], a[j]);
                assert_eq!(m[j], gfmul_q(x[j], y[j]), "mul");
            }
        }
    }

    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    fn avx2_affine_case<const B: i32>(g: &mut Rng) {
        for i in 0..N {
            let m = [g.word(), g.word()];
            // per quadword matrices, one matrix everywhere, or one matrix in each half
            let a: [u64; 8] = core::array::from_fn(|j| match i % 3 {
                0 => g.word(),
                1 => m[0],
                _ => m[j / 4],
            });
            // random x, or the two transpose constants (in every quadword, or all but one)
            let c = if i % 2 == 0 { 0x8040_2010_0804_0201u64 } else { 0x0102_0408_1020_4080 };
            let mut x: [u64; 8] = core::array::from_fn(|_| if i % 5 < 2 { c } else { g.word() });
            if i % 5 == 1 {
                x[(g.next() % 8) as usize] ^= 1 << (g.next() % 64);
            }
            let want: [u64; 8] = core::array::from_fn(|j| affine_q(x[j], a[j], B as u8));
            let (xh, ah): ([__m256i; 2], [__m256i; 2]) = (cast(x), cast(a));
            let half: [u64; 8] = cast([avx2::affine::<B>(xh[0], ah[0]), avx2::affine::<B>(xh[1], ah[1])]);
            assert_eq!(half, want, "avx2::affine B {B} x {x:x?} a {a:x?}");
            let whole: [u64; 8] = cast(affine_avx2::<B>(cast(x), cast(a)));
            assert_eq!(whole, want, "affine_avx2 B {B} x {x:x?} a {a:x?}");
        }
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    #[test]
    fn avx2_paths_match_the_plain_ones() {
        let mut g = Rng(6);
        avx2_affine_case::<0>(&mut g);
        avx2_affine_case::<0x63>(&mut g);
        avx2_affine_case::<0xff>(&mut g);
        for _ in 0..N {
            let (x, y): ([u64; 8], [u64; 8]) =
                (core::array::from_fn(|_| g.word()), core::array::from_fn(|_| g.word()));
            let r: [u64; 8] = cast(gfmul_avx2(cast(x), cast(y)));
            assert_eq!(
                r,
                core::array::from_fn::<u64, 8, _>(|j| gfmul_q(x[j], y[j])),
                "gfmul x {x:x?} y {y:x?}"
            );
        }
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn arm_clmul_matches_the_plain_one() {
        if !std::arch::is_aarch64_feature_detected!("pmull")
            || !std::arch::is_aarch64_feature_detected!("aes")
        {
            eprintln!("this CPU lacks PMULL: the path that needs it cannot run here");
            return;
        }
        let mut g = Rng(7);
        for _ in 0..N {
            for imm in [0x00, 0x01, 0x10, 0x11] {
                let (a, b): ([__m128i; 4], [__m128i; 4]) =
                    (core::array::from_fn(|_| g.m128()), core::array::from_fn(|_| g.m128()));
                let (mut h, mut p) = (a, a);
                // SAFETY: the check above found PMULL (and AES, which Rust's aes feature also names) on this CPU.
                unsafe { armhw::clmul(imm, &mut h, &b) };
                clmul_soft_lanes(imm, &mut p, &b);
                assert_eq!(
                    cast::<[__m128i; 4], [u128; 4]>(h),
                    cast::<[__m128i; 4], [u128; 4]>(p),
                    "imm {imm:#x}"
                );
            }
        }
    }
    #[cfg(target_arch = "aarch64")]
    #[test]
    fn arm_aes_matches_the_plain_one() {
        if !std::arch::is_aarch64_feature_detected!("aes")
            || !std::arch::is_aarch64_feature_detected!("pmull")
        {
            eprintln!("this CPU lacks AES: the paths that need it cannot run here");
            return;
        }
        let mut g = Rng(8);
        for _ in 0..N {
            for last in [false, true] {
                let (a, k): ([__m128i; 4], [__m128i; 4]) =
                    (core::array::from_fn(|_| g.m128()), core::array::from_fn(|_| g.m128()));
                let (mut h, mut p) = (a, a);
                // SAFETY: the check above found AES and PMULL on this CPU.
                unsafe { armhw::aes(last, &mut h, &k) };
                aes_soft_lanes(last, &mut p, &k);
                assert_eq!(
                    cast::<[__m128i; 4], [u128; 4]>(h),
                    cast::<[__m128i; 4], [u128; 4]>(p),
                    "last {last}"
                );
            }
            let (a, imm) = (g.m128(), (g.next() & 0xff) as i32);
            // SAFETY: the check above found AES and PMULL on this CPU.
            let h = with_rcon(imm, unsafe { armhw::keygen0(a) });
            assert_eq!(
                cast::<__m128i, u128>(h),
                cast::<__m128i, u128>(keygen_soft_outlined(imm, a)),
                "keygen imm {imm:#x}"
            );
        }
    }
}
