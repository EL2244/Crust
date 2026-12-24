//! The eight-lane transform that evaluates the key table's columns on a coset, for either prime.

use super::SUB;
use super::SUB_LOG;
use crate::boolean::merkle::DIG;
use crate::lattice::fq::*;
use aggregate_simd::isa::*;

/// Eight digests from their lanes, digest after digest.
pub(crate) fn out8(d: [V; DIG], o: &mut [u64]) {
    // SAFETY: [V; DIG] and [[u64; 8]; DIG] have the same size, and every bit pattern is a u64.
    let t: [[u64; 8]; DIG] = unsafe { core::mem::transmute(d) };
    for l in 0..8 {
        for i in 0..DIG {
            o[l * DIG + i] = t[i][l];
        }
    }
}

/// (w, floor(w 2^52 / M)), computed in two steps so that no intermediate value passes 64 bits.
#[inline(always)]
pub(crate) fn shoup_m<const M: u32>(w: u32) -> (u64, u64) {
    let (a, m) = ((w as u64) << 29, M as u64);
    (w as u64, ((a / m) << 23) + ((a % m) << 23) / m)
}

/// a w in [0, 2 M), for a below 2^52.
#[inline(always)]
pub(crate) fn mul_shoup_m<const M: u32>(a: V, w: (u64, u64)) -> V {
    let t = _mm512_madd52hi_epu64(vz(), a, sp(w.1));
    _mm512_and_si512(mac(mac(vz(), a, sp(w.0)), t, sp((1 << 52) - M as u64)), sp((1 << 52) - 1))
}

/// tw[n / 2 + j] = w_n^j for n = 2 to 8,192, for the prime M, whose units have the generator g.
pub(crate) fn twiddles_m<const M: u32>(g: u32) -> Vec<(u64, u64)> {
    let mut t = vec![(0, 0); SUB];
    for l in 1..=SUB_LOG {
        let w = powm(g, (M as u64 - 1) >> l, M);
        let mut x = 1;
        for j in 0..1 << (l - 1) {
            t[(1 << (l - 1)) + j] = shoup_m::<M>(x);
            x = mulm(x, w, M);
        }
    }
    t
}

/// Decimation in frequency: inputs below 2 M in natural order, outputs below 2^15 M in bit-reversed order.
pub(crate) fn dif_m<const M: u32>(a: &mut [V], tw: &[(u64, u64)]) {
    let mul_shoup = mul_shoup_m::<M>;
    let n = a.len();
    if n == 1 {
        return;
    }
    let off = sp((M as u64) << 14);
    if n == 2 {
        let (x, y) = (a[0], a[1]);
        a[0] = vadd(x, y);
        a[1] = vsub(vadd(x, off), y);
        return;
    }
    let m = n / 4;
    let (t1, t2) = (&tw[n / 2..n], &tw[m..2 * m]);
    for j in 0..m {
        let (x0, x1, x2, x3) = (a[j], a[j + m], a[j + 2 * m], a[j + 3 * m]);
        let (y0, y1) = (vadd(x0, x2), vadd(x1, x3));
        let (y2, y3) =
            (mul_shoup(vsub(vadd(x0, off), x2), t1[j]), mul_shoup(vsub(vadd(x1, off), x3), t1[j + m]));
        a[j] = vadd(y0, y1);
        a[j + m] = mul_shoup(vsub(vadd(y0, off), y1), t2[j]);
        a[j + 2 * m] = vadd(y2, y3);
        a[j + 3 * m] = mul_shoup(vsub(vadd(y2, off), y3), t2[j]);
    }
    for c in a.chunks_exact_mut(m) {
        dif_m::<M>(c, tw);
    }
}

/// The lanes of a, each below 2^52, reduced modulo M into o.
pub(crate) fn store_canon<const M: u32>(a: &[V], o: &mut [u32]) {
    for (x, c) in a.iter().zip(o.as_chunks_mut::<8>().0) {
        // SAFETY: c holds eight u32, which store32 writes.
        unsafe { store32(c.as_mut_ptr(), csubm::<M>(red52m::<M>(*x))) }
    }
}
