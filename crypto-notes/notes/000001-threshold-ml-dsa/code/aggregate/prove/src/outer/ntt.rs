//! The additive transform that encodes the opening's columns (aggregate-proof-system.md, section 4), with the points of
//! the circuits crate's module of the same name.
//!
//! The data is a sequence of blocks of eight consecutive rows in K8 vectors. A layer pairs rows i and i + 2^l of a
//! group by the butterfly a' = a + t b, b' = a' + b, with t the point cm of the pair's index above l.
pub use circuits::outer::ntt::*;

use crate::outer::simd::K8;

use aggregate_simd::isa::*;

/// a + t b.
#[inline(always)]
pub fn mul_add(a: K8, t: K8, b: K8) -> K8 {
    t.mul_wide(b).reduce_add(a)
}

/// Whether n = g 2^nl, computed without overflow: the passes read and write below g 2^nl alone.
fn spans(n: usize, g: usize, nl: usize) -> bool {
    nl < usize::BITS as usize && g.checked_mul(1usize << nl) == Some(n)
}

/// Runs nl layers on d, which holds 2^nl groups of g vectors. Group h stands for the rows whose index, shifted right by
/// the lowest of these layers, is base + h.
pub fn layers(d: &mut [K8], g: usize, nl: usize, base: usize) {
    assert!(spans(d.len(), g, nl), "d holds g 2^nl vectors");
    let p = d.as_mut_ptr();
    // SAFETY: the passes read and write d below g 2^nl = d.len(), checked above; base chooses points alone.
    unsafe { passes(p, p, g, nl, base, |i, v| *p.add(i) = v) }
}

/// As layers, reading src and leaving the result in d.
pub fn layers_from(src: &[K8], d: &mut [K8], g: usize, nl: usize, base: usize) {
    assert!(spans(d.len(), g, nl) && src.len() == d.len(), "src and d hold g 2^nl vectors");
    let p = d.as_mut_ptr();
    // SAFETY: as in layers: indices below g 2^nl = d.len() = src.len().
    unsafe { passes(src.as_ptr(), p, g, nl, base, |i, v| *p.add(i) = v) }
}

/// As layers_from, handing each result and its index to out; tmp is scratch space.
pub fn layers_to(src: &[K8], tmp: &mut [K8], g: usize, nl: usize, base: usize, out: impl FnMut(usize, K8)) {
    assert!(spans(tmp.len(), g, nl) && src.len() == tmp.len(), "src and tmp hold g 2^nl vectors");
    // SAFETY: as in layers: indices below g 2^nl = tmp.len() = src.len().
    unsafe { passes(src.as_ptr(), tmp.as_mut_ptr(), g, nl, base, out) }
}

/// The layers from nl down to 1, in steps of two layers, with one step of one layer first if nl is odd.
///
/// # Safety
/// s and d point to g 2^nl vectors each, and may be the same; out is called with indices below g 2^nl.
#[inline(always)]
unsafe fn passes(
    mut s: *const K8,
    d: *mut K8,
    g: usize,
    nl: usize,
    base: usize,
    mut out: impl FnMut(usize, K8),
) {
    // SAFETY: the steps read s and write d below g 2^nl, as the caller's duty allows.
    unsafe {
        let mut l = nl;
        if l == 0 {
            for i in 0..g {
                out(i, *s.add(i))
            }
        }
        if l % 2 == 1 {
            if l == 1 {
                return radix2(s, g, l, nl, base, out);
            }
            radix2(s, g, l, nl, base, |i, v| *d.add(i) = v);
            s = d;
            l -= 1;
        }
        while l > 2 {
            radix4(s, g, l, nl, base, |i, v| *d.add(i) = v);
            s = d;
            l -= 2;
        }
        if l == 2 {
            radix4(s, g, l, nl, base, out)
        }
    }
}

/// Layer l alone.
///
/// # Safety
/// s points to g 2^nl vectors and 1 <= l <= nl; out is called with indices below g 2^nl.
#[inline(always)]
unsafe fn radix2(s: *const K8, g: usize, l: usize, nl: usize, base: usize, mut out: impl FnMut(usize, K8)) {
    // SAFETY: i + q stays below g 2^nl, since j < 2^(nl - l) and q = g 2^(l - 1).
    unsafe {
        let (om, q) = (tables(), g << (l - 1));
        for j in 0..1usize << (nl - l) {
            let t = K8::splat(omega(om, 2 * ((base >> l) + j)));
            for i in 2 * q * j..2 * q * j + q {
                let b = *s.add(i + q);
                let a = mul_add(*s.add(i), t, b);
                out(i, a);
                out(i + q, a + b);
            }
        }
    }
}

/// Layers l and l - 1 in one pass.
///
/// # Safety
/// s points to g 2^nl vectors and 2 <= l <= nl; out is called with indices below g 2^nl.
#[inline(always)]
unsafe fn radix4(s: *const K8, g: usize, l: usize, nl: usize, base: usize, mut out: impl FnMut(usize, K8)) {
    // SAFETY: i + 3 q stays below g 2^nl, since j < 2^(nl - l) and q = g 2^(l - 2).
    unsafe {
        let (om, q) = (tables(), g << (l - 2));
        for j in 0..1usize << (nl - l) {
            let x = (base >> l) + j;
            let (t, t0) = (K8::splat(omega(om, 2 * x)), omega(om, 4 * x));
            let (t0, t1) = (K8::splat(t0), K8::splat(t0 ^ om.basis[1]));
            for i in 4 * q * j..4 * q * j + q {
                let (a, b, c, e) = (*s.add(i), *s.add(i + q), *s.add(i + 2 * q), *s.add(i + 3 * q));
                let p = t.mul_wide(c);
                let b1 = mul_add(b, t, e);
                let e1 = b1 + e;
                let a2 = (p + t0.mul_wide(b1)).reduce_add(a);
                let c2 = (p + t1.mul_wide(e1)).reduce_add(a + c);
                out(i, a2);
                out(i + q, a2 + b1);
                out(i + 2 * q, c2);
                out(i + 3 * q, c2 + e1);
            }
        }
    }
}

/// The three lowest layers inside each block of eight rows, for block number rb. The number of vectors is even.
#[inline]
pub fn low_layers(d: &mut [K8], rb: usize) {
    let om = tables();
    let b = &om.basis;
    {
        let t2 = K8::splat(omega(om, 2 * rb));
        let t1 = K8::splat(omega(om, 4 * rb)) + K8::from_array([0, 0, b[1], b[1], 0, 0, b[1], b[1]]);
        let s = b[1] ^ b[2];
        let t0 = K8::splat(omega(om, 8 * rb)) + K8::from_array([0, b[1], b[2], s, 0, b[1], b[2], s]);
        let ix = |a: [u64; 8]| K8::from_array(a).0;
        let (i1l, i1h) = (ix([0, 1, 8, 9, 4, 5, 12, 13]), ix([2, 3, 10, 11, 6, 7, 14, 15]));
        let (i0l, i0h) = (ix([0, 8, 2, 10, 4, 12, 6, 14]), ix([1, 9, 3, 11, 5, 13, 7, 15]));
        let (fa, fb) = (ix([0, 8, 1, 9, 2, 10, 3, 11]), ix([4, 12, 5, 13, 6, 14, 7, 15]));
        for p in d.as_chunks_mut::<2>().0.iter_mut() {
            let lo = K8(_mm512_shuffle_i64x2::<0x44>(p[0].0, p[1].0));
            let hi = K8(_mm512_shuffle_i64x2::<0xee>(p[0].0, p[1].0));
            let lo = mul_add(lo, t2, hi);
            let hi = lo + hi;
            let l = K8(_mm512_permutex2var_epi64(lo.0, i1l, hi.0));
            let h = K8(_mm512_permutex2var_epi64(lo.0, i1h, hi.0));
            let l = mul_add(l, t1, h);
            let h = l + h;
            let lo = K8(_mm512_permutex2var_epi64(l.0, i0l, h.0));
            let hi = K8(_mm512_permutex2var_epi64(l.0, i0h, h.0));
            let lo = mul_add(lo, t0, hi);
            let hi = lo + hi;
            p[0] = K8(_mm512_permutex2var_epi64(lo.0, fa, hi.0));
            p[1] = K8(_mm512_permutex2var_epi64(lo.0, fb, hi.0));
        }
    }
}
