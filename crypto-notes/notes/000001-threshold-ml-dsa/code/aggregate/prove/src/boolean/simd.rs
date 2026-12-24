//! Vector kernels for the provers of the Boolean half (specs/aggregate-inner-proof.md, section 8).
//! It re-exports `circuits::boolean::simd`, so paths into this module reach the shared kernels too.
//! The kernels defined here serve the provers alone.
//! They are the GF(2^8) affine maps and products, the byte and bit transposes, and the conversions between
//! words, byte planes and `E8` blocks, with the accumulator `Acc3` and the shared pointer `SyncPtr`.
pub use circuits::boolean::simd::*;

use crate::boolean::field::*;

/// Applies the 8 by 8 bit matrix `m` to every byte of `x`, with `m` built as by `gfni_matrix`.
#[inline(always)]
pub fn affine(x: V, m: u64) -> V {
    _mm512_gf2p8affine_epi64_epi8::<0>(x, splat(m))
}
/// Multiplies byte by byte in GF(2^8) modulo `x^8 + x^4 + x^3 + x + 1`.
#[inline(always)]
pub fn f8mul(a: V, b: V) -> V {
    _mm512_gf2p8mul_epi8(a, b)
}
/// Builds the affine matrix operand that maps input bit `b` of a byte to the output byte `cols[b]`.
pub fn gfni_matrix(cols: [u8; 8]) -> u64 {
    // Transpose so that row i holds bit i of every column, then reverse the rows.
    let mut x = u64::from_le_bytes(cols);
    // Round k, s = 2^k: (r, c) trades with (r + s, c - s), 7s bits higher, where r & s == 0 and c & s != 0.
    const LOW_SIDE: [u64; 3] = [0x00aa00aa00aa00aa, 0x0000cccc0000cccc, 0x00000000f0f0f0f0];
    for (k, &low_side) in LOW_SIDE.iter().enumerate() {
        let unequal = (x ^ (x >> (7 << k))) & low_side;
        x ^= unequal | (unequal << (7 << k));
    }
    x.swap_bytes()
}
/// For each byte `q` of an element of `E`, the matrix that maps a byte `x` to byte `q` of the sum of `w[b]`.
/// The sum runs over the set bits `b` of `x`.
pub fn gfni_matrices_e(w: &[E; 8]) -> [u64; E::BYTES] {
    crate::boolean::arr::from_fn(|q| {
        gfni_matrix(crate::boolean::arr::from_fn(|b| (w[b].0[q >> 3] >> (8 * (q & 7))) as u8))
    })
}
/// The byte permutation of `transpose_bytes`: output byte `8 s + k` takes input byte `8 k + s`.
const BT: [u8; 64] = {
    let mut t = [0u8; 64];
    let mut i = 0;
    while i < 64 {
        t[i] = ((i & 7) * 8 + (i >> 3)) as u8;
        i += 1;
    }
    t
};
/// Transposes the 8 by 8 bytes of one vector: byte `k` of lane `s` takes byte `s` of lane `k`.
/// The map is its own inverse.
#[inline(always)]
pub fn transpose_bytes(x: V) -> V {
    // SAFETY: `BT` holds 64 bytes, so the unaligned 64-byte load from its start stays inside it.
    unsafe { _mm512_permutexvar_epi8(_mm512_loadu_si512(BT.as_ptr() as *const _), x) }
}
/// Like `gfni_matrices_e` for the eight values of `e`, with the bit order reversed.
/// Lane `q` of limb `l` is the matrix that maps bit `7 - k` of a byte to byte `8 l + q` of value `k`.
#[inline(always)]
pub fn matrices_rev(e: E8) -> E8 {
    E8(crate::boolean::arr::map(e.0, |x| {
        _mm512_gf2p8affine_epi64_epi8::<0>(splat(0x0102040810204080), transpose_bytes(x))
    }))
}
/// Turns 64 words into 8 byte planes: vector `g` holds words `8 g` to `8 g + 7`.
/// Byte `i` of plane `s` is byte `s` of word `i`.
#[inline(always)]
pub fn words_to_planes(w: [V; 8]) -> [V; 8] {
    transpose8x8_q(crate::boolean::arr::map(w, transpose_bytes))
}
/// Turns 8 byte planes back into 64 words. This is the inverse of `words_to_planes`.
#[inline(always)]
pub fn planes_to_words(p: [V; 8]) -> [V; 8] {
    crate::boolean::arr::map(transpose8x8_q(p), transpose_bytes)
}
/// Transposes the bits of each 64-bit lane read as an 8 by 8 matrix.
/// Bit `k` of output byte `i` is bit `i` of input byte `k`.
#[inline(always)]
pub fn transpose_bits(x: V) -> V {
    // After this step, bit k of byte i is bit i of input byte 7 - k.
    let y = _mm512_gf2p8affine_epi64_epi8::<0>(splat(0x8040201008040201), x);
    _mm512_gf2p8affine_epi64_epi8::<0>(y, splat(0x8040201008040201))
}
/// Transposes bits like `transpose_bits`, with the bit order reversed, in one instruction.
/// Bit `k` of output byte `i` is bit `i` of input byte `7 - k`.
#[inline(always)]
pub fn transpose_bits_rev(x: V) -> V {
    _mm512_gf2p8affine_epi64_epi8::<0>(splat(0x8040201008040201), x)
}
/// Unreduced sum of products of `E8` values by eight `K` values. For limb `l`, entry `2 l` holds the
/// carry-less products of the even lanes and entry `2 l + 1` the odd lanes.
#[derive(Copy, Clone)]
pub struct Acc3(pub [V; 2 * ED]);
impl Acc3 {
    /// Returns the empty sum.
    #[inline(always)]
    pub fn zero() -> Acc3 {
        Acc3([zero(); 2 * ED])
    }
    /// Adds the carry-less products of the limbs of `a` by the eight values of `k`, lane by lane.
    #[inline(always)]
    pub fn add_prod_k(&mut self, a: E8, k: V) {
        for i in 0..ED {
            self.0[2 * i] = xor(self.0[2 * i], cl0(a.0[i], k));
            self.0[2 * i + 1] = xor(self.0[2 * i + 1], cl1(a.0[i], k));
        }
    }
    /// Reduces the sums into eight values of `E`, one for each lane.
    #[inline(always)]
    pub fn reduce(self) -> E8 {
        let s = self.0;
        E8(crate::boolean::arr::from_fn(|l| reduce8(s[2 * l], s[2 * l + 1])))
    }
    /// Returns the sum of the eight values that `reduce` gives, adding the lanes before one reduction.
    #[inline(always)]
    pub fn total(self) -> E {
        E(crate::boolean::arr::from_fn(|l| {
            let v = xor(self.0[2 * l], self.0[2 * l + 1]);
            let x = _mm256_xor_si256(_mm512_castsi512_si256(v), _mm512_extracti64x4_epi64::<1>(v));
            let x = _mm_xor_si128(_mm256_castsi256_si128(x), _mm256_extracti128_si256::<1>(x));
            reduce128(_mm_cvtsi128_si64(x) as u64 as u128 | (_mm_extract_epi64::<1>(x) as u64 as u128) << 64)
        }))
    }
}
/// Turns `E::BYTES` byte planes into 64 elements of `E` as eight `E8` blocks.
/// Byte `i` of plane `q` is byte `q` of element `i`, and block `g` holds elements `8 g` to `8 g + 7`.
#[inline(always)]
pub fn planes_to_e8(p: &[V; E::BYTES]) -> [E8; 8] {
    let l = |k: usize| {
        planes_to_words([
            p[8 * k],
            p[8 * k + 1],
            p[8 * k + 2],
            p[8 * k + 3],
            p[8 * k + 4],
            p[8 * k + 5],
            p[8 * k + 6],
            p[8 * k + 7],
        ])
    };
    let mut o = [E8::zero(); 8];
    for k in 0..ED {
        let a = l(k);
        for g in 0..8 {
            o[g].0[k] = a[g];
        }
    }
    o
}
/// Turns eight `E8` blocks back into byte planes. This is the inverse of `planes_to_e8`.
#[inline(always)]
pub fn e8_to_planes(e: &[E8; 8]) -> [V; E::BYTES] {
    let l = |k: usize| words_to_planes(crate::boolean::arr::from_fn(|g| e[g].0[k]));
    let mut o = [zero(); E::BYTES];
    for k in 0..ED {
        let a = l(k);
        for q in 0..8 {
            o[8 * k + q] = a[q];
        }
    }
    o
}
/// A raw pointer that parallel closures may share.
/// Each user must ensure that no place written by one thread is read or written by another.
/// The memory must outlive the threads, and values of `T` must be safe to use from those threads.
#[derive(Copy, Clone)]
pub struct SyncPtr<T>(pub *mut T);
// SAFETY: a `SyncPtr` only carries an address, and each access through it is in its user's unsafe
// block. Each user ensures that values of `T` may be used from the receiving thread and that no data
// race occurs.
unsafe impl<T> Send for SyncPtr<T> {}
// SAFETY: sharing the address is sound for the same reason. Users ensure that no place written by one
// thread is accessed by another, and that values of `T` may be used from every sharing thread.
unsafe impl<T> Sync for SyncPtr<T> {}
impl<T> SyncPtr<T> {
    /// Returns the raw pointer.
    #[inline(always)]
    pub fn get(self) -> *mut T {
        self.0
    }
}
