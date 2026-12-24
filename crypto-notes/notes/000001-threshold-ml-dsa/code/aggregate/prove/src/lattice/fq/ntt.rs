//! FIPS 204's NTT and its inverse over F_q on 32 vectors of eight 64-bit lanes, with 52-bit multiplies
//! (AVX-512 IFMA, or aggregate_simd's emulation of it), and the lane-wise arithmetic modulo q, and modulo the
//! prime of half 1, that the other kernels use. Inside a transform only a lane's low 52 bits count: they hold
//! an integer congruent to the coefficient modulo q, which stays below 2^52.

use super::Q;
use super::invq;
use super::mulq;
use super::powq;
use crate::boolean::simd::load;
use crate::boolean::simd::transpose8x8_q;
use aggregate_simd::isa::*;

/// q as a word.
const Q64: u64 = Q as u64;

/// Eight lanes of 64 bits.
pub type V = __m512i;
/// x in each lane.
#[inline(always)]
pub fn sp(x: u64) -> V {
    _mm512_set1_epi64(x as i64)
}
/// Zero in each lane.
#[inline(always)]
pub fn vz() -> V {
    _mm512_setzero_si512()
}
/// The lane-wise sum modulo 2^64.
#[inline(always)]
pub fn vadd(a: V, b: V) -> V {
    _mm512_add_epi64(a, b)
}
/// The lane-wise difference modulo 2^64.
#[inline(always)]
pub fn vsub(a: V, b: V) -> V {
    _mm512_sub_epi64(a, b)
}
/// acc plus the low 52 bits of a b, lane by lane, for a and b below 2^52.
#[inline(always)]
pub fn mac(acc: V, a: V, b: V) -> V {
    _mm512_madd52lo_epu64(acc, a, b)
}
/// The low 52 bits.
const M52: u64 = (1 << 52) - 1;
/// The low 52 bits of x, reduced into [0, 2q).
#[inline(always)]
pub fn red52(x: V) -> V {
    red52m::<Q>(x)
}
/// red52 for the prime M.
#[inline(always)]
pub(crate) fn red52m<const M: u32>(x: V) -> V {
    let t = _mm512_madd52hi_epu64(vz(), x, sp((1 << 52) / M as u64));
    _mm512_and_si512(mac(x, t, sp((1 << 52) - M as u64)), sp(M52))
}
/// A lane in [0, 2q) reduced into [0, q).
#[inline(always)]
pub fn csub(x: V) -> V {
    csubm::<Q>(x)
}
/// csub for the prime M.
#[inline(always)]
pub(crate) fn csubm<const M: u32>(x: V) -> V {
    _mm512_min_epu64(x, vsub(x, sp(M as u64)))
}
/// Eight u32 from p, one a lane.
///
/// # Safety
///
/// p is valid for reads of eight u32, 32 bytes. No alignment is needed.
#[inline(always)]
pub unsafe fn load32(p: *const u32) -> V {
    // SAFETY: the caller's duty above. The load is unaligned.
    unsafe { _mm512_cvtepu32_epi64(_mm256_loadu_si256(p as *const _)) }
}
/// The low 32 bits of each lane, to eight u32 at p.
///
/// # Safety
///
/// p is valid for writes of eight u32, 32 bytes. No alignment is needed.
#[inline(always)]
pub unsafe fn store32(p: *mut u32, v: V) {
    // SAFETY: the caller's duty above. The store is unaligned.
    unsafe { _mm256_storeu_si256(p as *mut _, _mm512_cvtepi64_epi32(v)) }
}
/// FIPS 204's zeta^brv8(k), with zeta = 1753.
const fn zeta(k: usize) -> u32 {
    powq(1753, ((k as u8).reverse_bits()) as u64)
}
/// (w, floor(w 2^52 / q)), the form of a twiddle that mulw takes.
const fn shoup(w: u32) -> [u64; 2] {
    [w as u64, (((w as u128) << 52) / Q as u128) as u64]
}
/// The twiddles of the first five layers, forward then inverse, by their index k below 32.
static ZS: [[[u64; 2]; 32]; 2] = {
    let mut t = [[[0; 2]; 32]; 2];
    let mut k = 1;
    while k < 32 {
        t[0][k] = shoup(zeta(k));
        t[1][k] = shoup(invq(zeta(k)));
        k += 1;
    }
    t
};
/// The twiddles of the last three layers, forward then inverse: by block of 64 coefficients, by vector of
/// seven, then (w, w') and lane.
static ZV: [[[[[u64; 8]; 2]; 7]; 4]; 2] = {
    let mut t = [[[[[0; 8]; 2]; 7]; 4]; 2];
    let mut i = 0;
    while i < 4 * 7 * 8 {
        let (b, v, l) = (i / 56, i / 8 % 7, i % 8);
        let c = 8 * b + l;
        let k = if v == 0 {
            32 + c
        } else if v < 3 {
            64 + 2 * c + v - 1
        } else {
            128 + 4 * c + v - 3
        };
        let (f, g) = (shoup(zeta(k)), shoup(invq(zeta(k))));
        t[0][b][v][0][l] = f[0];
        t[0][b][v][1][l] = f[1];
        t[1][b][v][0][l] = g[0];
        t[1][b][v][1][l] = g[1];
        i += 1;
    }
    t
};
/// A twiddle in Shoup's form, in every lane.
type Tw = (V, V);
/// y w modulo 2^52, in [0, 2q), for a twiddle w in Shoup's form.
#[inline(always)]
fn mulw(y: V, w: Tw) -> V {
    mac(mac(vz(), y, w.0), _mm512_madd52hi_epu64(vz(), y, w.1), sp((1 << 52) - Q64))
}
/// Twiddle k of the first five layers in direction d.
#[inline(always)]
fn zs(d: usize, k: usize) -> Tw {
    (sp(ZS[d][k][0]), sp(ZS[d][k][1]))
}
/// Twiddle vector v of block b of the last three layers in direction d.
#[inline(always)]
fn zv(d: usize, b: usize, v: usize) -> Tw {
    // SAFETY: each pointer is to a [u64; 8], the 64 bytes that the unaligned load reads.
    unsafe { (load(ZV[d][b][v][0].as_ptr()), load(ZV[d][b][v][1].as_ptr())) }
}
/// A forward butterfly on a[i] and a[j].
#[inline(always)]
fn ct(a: &mut [V], i: usize, j: usize, w: Tw) {
    let r = mulw(a[j], w);
    a[j] = vsub(vadd(a[i], sp(2 * Q64)), r);
    a[i] = vadd(a[i], r);
}
/// An inverse butterfly on a[i] and a[j]. k q must be at least the value of a[j].
#[inline(always)]
fn gs(a: &mut [V], i: usize, j: usize, w: Tw, k: u64) {
    let (x, y) = (a[i], a[j]);
    a[i] = vadd(x, y);
    a[j] = mulw(vsub(vadd(x, sp(k * Q64)), y), w);
}
/// out = NTT(x + off) in [0, q), off being added to each coefficient modulo 2^32.
pub fn ntt(x: &[u32; 256], off: u32, out: &mut [u32; 256]) {
    // SAFETY: ld(i) reads x[8 i..8 i + 8] with i = g + 8 j at most 31, and store32 writes out[64 b + 8
    // i..][..8] with b < 4 and i < 8, all inside the 256 entries. Both are unaligned.
    unsafe {
        let mut t = [vz(); 32];
        let ld = |i: usize| {
            _mm512_cvtepu32_epi64(_mm256_add_epi32(
                _mm256_loadu_si256(x.as_ptr().add(8 * i) as *const _),
                _mm256_set1_epi32(off as i32),
            ))
        };
        for g in 0..8 {
            let mut a: [V; 4] = crate::boolean::arr::from_fn(|i| ld(g + 8 * i));
            ct(&mut a, 0, 2, zs(0, 1));
            ct(&mut a, 1, 3, zs(0, 1));
            ct(&mut a, 0, 1, zs(0, 2));
            ct(&mut a, 2, 3, zs(0, 3));
            for i in 0..4 {
                t[g + 8 * i] = a[i];
            }
        }
        for b in 0..4 {
            let mut a: [V; 8] = crate::boolean::arr::from_fn(|i| t[8 * b + i]);
            for i in 0..4 {
                ct(&mut a, i, i + 4, zs(0, 4 + b));
            }
            for i in [0, 1, 4, 5] {
                ct(&mut a, i, i + 2, zs(0, 8 + 2 * b + i / 4));
            }
            for i in [0, 2, 4, 6] {
                ct(&mut a, i, i + 1, zs(0, 16 + 4 * b + i / 2));
            }
            a = transpose8x8_q(a);
            for i in 0..4 {
                ct(&mut a, i, i + 4, zv(0, b, 0));
            }
            for i in [0, 1, 4, 5] {
                ct(&mut a, i, i + 2, zv(0, b, 1 + i / 4));
            }
            for i in [0, 2, 4, 6] {
                ct(&mut a, i, i + 1, zv(0, b, 3 + i / 2));
            }
            a = transpose8x8_q(a);
            for i in 0..8 {
                store32(out.as_mut_ptr().add(64 * b + 8 * i), csub(red52(a[i])));
            }
        }
    }
}
/// out = scale NTT^-1(x) + add modulo q, in [0, q), for x and add in [0, q).
pub fn intt(x: &[u32; 256], scale: u32, add: u32, out: &mut [u32; 256]) {
    // SAFETY: load32 reads x[64 b + 8 i..][..8] with b < 4 and i < 8, and store32 writes out[8 (g + 8
    // i)..][..8] with g < 8 and i < 4, all inside the 256 entries.
    unsafe {
        let mut t = [vz(); 32];
        for b in 0..4 {
            let mut a: [V; 8] =
                transpose8x8_q(crate::boolean::arr::from_fn(|i| load32(x.as_ptr().add(64 * b + 8 * i))));
            for i in [0, 2, 4, 6] {
                gs(&mut a, i, i + 1, zv(1, b, 3 + i / 2), 2);
            }
            for i in [0, 1, 4, 5] {
                gs(&mut a, i, i + 2, zv(1, b, 1 + i / 4), 4);
            }
            for i in 0..4 {
                gs(&mut a, i, i + 4, zv(1, b, 0), 8);
            }
            a = transpose8x8_q(a);
            for i in [0, 2, 4, 6] {
                gs(&mut a, i, i + 1, zs(1, 16 + 4 * b + i / 2), 16);
            }
            for i in [0, 1, 4, 5] {
                gs(&mut a, i, i + 2, zs(1, 8 + 2 * b + i / 4), 32);
            }
            for i in 0..4 {
                gs(&mut a, i, i + 4, zs(1, 4 + b), 64);
            }
            t[8 * b..8 * b + 8].copy_from_slice(&a);
        }
        let s = mulq(scale, invq(256));
        let w = |v: u32| {
            let p = shoup(v);
            (sp(p[0]), sp(p[1]))
        };
        let (s0, s1) = (w(s), w(mulq(s, ZS[1][1][0] as u32)));
        for g in 0..8 {
            let mut a: [V; 4] = crate::boolean::arr::from_fn(|i| t[g + 8 * i]);
            gs(&mut a, 0, 1, zs(1, 2), 128);
            gs(&mut a, 2, 3, zs(1, 3), 128);
            gs(&mut a, 0, 2, s1, 256);
            gs(&mut a, 1, 3, s1, 256);
            a[0] = mulw(a[0], s0);
            a[1] = mulw(a[1], s0);
            for i in 0..4 {
                let v = csub(_mm512_and_si512(a[i], sp(M52)));
                store32(out.as_mut_ptr().add(8 * (g + 8 * i)), csub(vadd(v, sp(add as u64))));
            }
        }
    }
}
/// Any 64-bit lanes reduced into [0, 2q).
#[inline(always)]
pub fn red64(x: V) -> V {
    red64m::<Q>(x)
}
/// red64 for the prime M.
#[inline(always)]
pub(crate) fn red64m<const M: u32>(x: V) -> V {
    red52m::<M>(mac(
        _mm512_and_si512(x, sp((1 << 40) - 1)),
        _mm512_srli_epi64::<40>(x),
        sp((1 << 40) % M as u64),
    ))
}
