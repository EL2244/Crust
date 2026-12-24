//! Eight elements of E limb by limb, and their products. Each function is unsafe since it runs the
//! instructions of the module that includes this file.
use super::*;

pub(super) type Z = __m512i;
pub(super) type Y = __m256i;
/// Eight elements, limb by limb.
#[derive(Clone, Copy)]
pub(super) struct E8<const D: usize>(pub(super) [Z; D]);
/// Eight products before their reduction: even lanes first, then odd lanes.
#[derive(Clone, Copy)]
pub(super) struct W8<const D: usize>(pub(super) [[Z; 2]; D]);

il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn zz() -> Z {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { _mm512_setzero_si512() }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn xr(a: Z, b: Z) -> Z {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { _mm512_xor_si512(a, b) }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn x3(a: Z, b: Z, c: Z) -> Z {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { _mm512_ternarylogic_epi64::<0x96>(a, b, c) }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn kmw(a: Z, b: Z) -> [Z; 2] {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { [_mm512_clmulepi64_epi128::<0x00>(a, b), _mm512_clmulepi64_epi128::<0x11>(a, b)] }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn kw2(a: [Z; 2], b: [Z; 2]) -> [Z; 2] {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { [xr(a[0], b[0]), xr(a[1], b[1])] }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn kw3(a: [Z; 2], b: [Z; 2], c: [Z; 2]) -> [Z; 2] {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { [x3(a[0], b[0], c[0]), x3(a[1], b[1], c[1])] }
    }
);
il!(
    /// The product with X of values of 128 bits and degree at most 126.
    ///
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn shl1(x: Z) -> Z {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            _mm512_or_si512(_mm512_slli_epi64::<1>(x), _mm512_srli_epi64::<63>(_mm512_bslli_epi128::<8>(x)))
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn kw_mulx(a: [Z; 2]) -> [Z; 2] {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { [shl1(a[0]), shl1(a[1])] }
    }
);
il!(
    /// The product with X in K.
    ///
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn k_mulx(a: Z) -> Z {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            _mm512_ternarylogic_epi64::<0x78>(
                _mm512_add_epi64(a, a),
                _mm512_srai_epi64::<63>(a),
                _mm512_set1_epi64(0x1b),
            )
        }
    }
);
il!(
    /// a plus the reduction of eight values of degree at most 127.
    ///
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn red_add(w: [Z; 2], a: Z) -> Z {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let lo = _mm512_unpacklo_epi64(w[0], w[1]);
            let hi = _mm512_unpackhi_epi64(w[0], w[1]);
            let top = overflow(hi);
            let v = xr(hi, _mm512_add_epi64(hi, hi));
            x3(x3(lo, a, top), v, _mm512_slli_epi64::<3>(v))
        }
    }
);
/// The products of Karatsuba over four limbs.
pub(super) const KN: usize = 9;
il!(
    /// The operands of the products of Karatsuba.
    ///
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn kar<const D: usize>(a: E8<D>) -> [Z; 9] {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let a = a.0;
            let (c, d) = (a[2], a[D - 1]);
            [
                a[0],
                a[1],
                xr(a[0], a[1]),
                c,
                d,
                xr(c, d),
                xr(a[0], c),
                xr(a[1], d),
                xr(xr(a[0], c), xr(a[1], d)),
            ]
        }
    }
);
il!(
    /// The product from those products, or from sums of them.
    ///
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn kar_end<const D: usize>(p: [[Z; 2]; 9]) -> W8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let mut r = [[zz(); 2]; D];
            let (l0, l1, l2) = (p[0], kw3(p[2], p[0], p[1]), p[1]);
            let (h0, h1, h2) = (p[3], kw3(p[5], p[3], p[4]), p[4]);
            let (m0, m1, m2) = (p[6], kw3(p[8], p[6], p[7]), p[7]);
            let (e, t) = (kw2(l2, h0), kw2(h1, h2));
            let c4 = kw3(m2, h2, e);
            let u = kw2(c4, t);
            r[0] = kw2(l0, u);
            r[1] = kw3(l1, c4, kw_mulx(u));
            r[2] = kw3(kw3(e, m0, l0), h1, kw_mulx(t));
            r[D - 1] = kw3(kw2(m1, l1), c4, kw_mulx(h2));
            W8(r)
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn mulw<const D: usize>(a: E8<D>, b: E8<D>) -> W8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let (ka, kb) = (kar(a), kar(b));
            let mut p = [[zz(); 2]; 9];
            for i in 0..KN {
                p[i] = kmw(ka[i], kb[i])
            }
            kar_end::<D>(p)
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn w_zero<const D: usize>() -> W8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { W8([[zz(); 2]; D]) }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn w_add<const D: usize>(a: W8<D>, b: W8<D>) -> W8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let mut r = a;
            for l in 0..D {
                r.0[l] = kw2(a.0[l], b.0[l])
            }
            r
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn reduce_add<const D: usize>(w: W8<D>, a: E8<D>) -> E8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let mut r = a;
            for l in 0..D {
                r.0[l] = red_add(w.0[l], a.0[l])
            }
            r
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn reduce<const D: usize>(w: W8<D>) -> E8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { reduce_add(w, e_zero()) }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn mul<const D: usize>(a: E8<D>, b: E8<D>) -> E8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { reduce(mulw(a, b)) }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn mul_kw<const D: usize>(a: E8<D>, k: Z) -> W8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let mut r = [[zz(); 2]; D];
            for l in 0..D {
                r[l] = kmw(a.0[l], k)
            }
            W8(r)
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn e_zero<const D: usize>() -> E8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { E8([zz(); D]) }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn e_add<const D: usize>(a: E8<D>, b: E8<D>) -> E8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let mut r = a;
            for l in 0..D {
                r.0[l] = xr(a.0[l], b.0[l])
            }
            r
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn mul_y<const D: usize>(a: E8<D>) -> E8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let a = a.0;
            let mut r = a;
            let t = a[D - 1];
            r[0] = t;
            r[1] = x3(a[0], t, k_mulx(t));
            r[2] = a[1];
            r[D - 1] = xr(a[2], t);
            E8(r)
        }
    }
);
