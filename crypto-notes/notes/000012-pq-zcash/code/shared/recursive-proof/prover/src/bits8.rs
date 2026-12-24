//! Products of bit matrices with vectors over F, eight words at a time. A plane holds one element for each of the 64 bits of a word.
use crate::field::*;
use crate::product::Tab;

pub type Plane = [F8; 8];
pub fn plane0() -> Plane {
    [F8::zero(); 8]
}
pub fn plane(f: impl Fn(usize) -> F) -> Plane {
    std::array::from_fn(|g| F8::from_fn(|i| f(8 * g + i)))
}
pub fn unplane(p: &Plane) -> impl Iterator<Item = F> + '_ {
    p.iter().flat_map(|x| x.un())
}
/// Adds a to the lanes whose bit of m is set.
#[inline(always)]
pub fn add_masked(s: &mut Plane, m: u64, a: F8) {
    for g in 0..8 {
        s[g] = s[g].add(a.mask((m >> (8 * g)) as u8));
    }
}
/// In each lane, entry d mod 8 of the table.
#[inline(always)]
pub fn look_up(t: &F8, d: crate::simd::V) -> F8 {
    F8([permute(t.0[0], d), permute(t.0[1], d), permute(t.0[2], d)])
}
pub use imp::*;

// scatter: s[lane] += sum over n of (bit lane of word n) a_n, with a prepared, the words transposed, and s finished at the end.
// gather: s[n] += sum over lanes of (bit lane of word n) m[lane], with m prepared.
#[cfg(all(
    target_feature = "avx512f",
    target_feature = "avx512vl",
    target_feature = "avx512bw",
    target_feature = "vpclmulqdq",
    target_feature = "gfni",
    target_feature = "avx512vbmi"
))]
mod imp {
    use super::*;
    use crate::simd::V;
    use std::arch::x86_64::*;
    pub type Acc = F8;
    #[inline(always)]
    pub fn widen(x: &[u32; 8]) -> V {
        unsafe { V(_mm512_cvtepu32_epi64(_mm256_loadu_si256(x.as_ptr() as _))) }
    }
    /// Lane i takes lane at[i] mod 8 of x.
    #[inline(always)]
    pub fn permute(x: V, at: V) -> V {
        unsafe { V(_mm512_permutexvar_epi64(at.0, x.0)) }
    }
    /// The entries of a at eight indices.
    #[inline(always)]
    pub fn pick(a: &[F], i: &[u32; 8]) -> F8 {
        let at = widen(i);
        assert!(unsafe { _mm512_cmpge_epu64_mask(at.0, V::splat64(a.len() as u64).0) } == 0);
        let (at, p) = (unsafe { _mm512_add_epi64(at.0, at.shl64::<1>().0) }, a.as_ptr() as *const i64);
        unsafe {
            F8([
                V(_mm512_i64gather_epi64::<8>(at, p)),
                V(_mm512_i64gather_epi64::<8>(at, p.add(1))),
                V(_mm512_i64gather_epi64::<8>(at, p.add(2))),
            ])
        }
    }
    #[inline(always)]
    pub fn less(x: V, n: u64) -> V {
        unsafe { V(_mm512_sub_epi64(x.0, V::splat64(n).0)) }
    }
    /// In each lane, a word whose bit i < 3 is that of w[i] rotated right by p[i].
    #[inline(always)]
    pub fn digit(w: [V; 3], p: [V; 3]) -> V {
        let (a, b, c) =
            unsafe { (_mm512_rorv_epi64(w[0].0, p[0].0), _mm512_rorv_epi64(w[1].0, p[1].0), _mm512_rorv_epi64(w[2].0, p[2].0)) };
        V::splat64(1).select(V(a), V::splat64(2).select(V(b), V(c)))
    }
    /// In each lane, entry d mod 8 of table number t.
    #[inline(always)]
    pub fn look_up_each(tab: &[Tab], t: V, d: V) -> F8 {
        assert!(unsafe { _mm512_cmpge_epu64_mask(t.0, V::splat64(tab.len() as u64).0) } == 0);
        let at = unsafe { _mm512_add_epi64(t.shl64::<4>().0, d.and(V::splat64(7)).0) };
        let at = unsafe { _mm512_add_epi64(at, _mm512_add_epi64(at, at)) };
        let p = tab.as_ptr() as *const i64;
        unsafe {
            F8([
                V(_mm512_i64gather_epi64::<8>(at, p)),
                V(_mm512_i64gather_epi64::<8>(at, p.add(1))),
                V(_mm512_i64gather_epi64::<8>(at, p.add(2))),
            ])
        }
    }
    pub fn acc0() -> Acc {
        F8::zero()
    }
    const fn bytes(rev: bool) -> __m512i {
        let mut t = [0u8; 64];
        let mut i = 0;
        while i < 64 {
            t[i] = (8 * if rev { 7 - i % 8 } else { i % 8 } + i / 8) as u8;
            i += 1;
        }
        unsafe { std::mem::transmute(t) }
    }
    const T: __m512i = bytes(false);
    const R: __m512i = bytes(true);
    #[inline(always)]
    fn affine(x: u64, a: V) -> V {
        unsafe { V(_mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(x as i64), a.0)) }
    }
    #[inline(always)]
    pub fn prepare(a: F8) -> F8 {
        F8(a.0.map(|x| affine(0x0102040810204080, unsafe { V(_mm512_permutexvar_epi8(R, x.0)) })))
    }
    #[inline(always)]
    pub fn transposed(w: &[u64; 8]) -> [u64; 8] {
        affine(0x8040201008040201, unsafe { V(_mm512_permutexvar_epi8(R, V::from_words(*w).0)) }).words()
    }
    #[inline(always)]
    pub fn scatter(s: &mut Plane, a: F8, t: &[u64; 8]) {
        for g in 0..8 {
            s[g] = s[g].add(F8(a.0.map(|x| affine(t[g], x))));
        }
    }
    #[inline(always)]
    pub fn finish(s: &mut Plane) {
        for g in s {
            *g = gathered(g);
        }
    }
    #[inline(always)]
    pub fn gather(s: &mut Acc, m: &Plane, w: &[u64; 8]) {
        let t = unsafe { V(_mm512_permutexvar_epi8(T, V::from_words(*w).0)) }.words();
        for g in 0..8 {
            *s = s.add(F8(m[g].0.map(|x| affine(t[g], x))));
        }
    }
    #[inline(always)]
    pub fn gathered(s: &Acc) -> F8 {
        F8(s.0.map(|x| unsafe { V(_mm512_permutexvar_epi8(T, x.0)) }))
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
mod imp {
    use super::*;
    use crate::simd::V;
    pub type Acc = Plane;
    pub fn widen(x: &[u32; 8]) -> V {
        V::from_words(x.map(|x| x as u64))
    }
    pub fn permute(x: V, at: V) -> V {
        V::from_words(at.words().map(|i| x.words()[i as usize & 7]))
    }
    pub fn pick(a: &[F], i: &[u32; 8]) -> F8 {
        F8::from_fn(|k| a[i[k] as usize])
    }
    pub fn less(x: V, n: u64) -> V {
        V::from_words(x.words().map(|x| x.wrapping_sub(n)))
    }
    pub fn digit(w: [V; 3], p: [V; 3]) -> V {
        let (w, p) = (w.map(|x| x.words()), p.map(|x| x.words()));
        V::from_words(std::array::from_fn(|i| (0..3).map(|k| w[k][i].rotate_right(p[k][i] as u32 % 64) & 1 << k).sum()))
    }
    pub fn look_up_each(tab: &[Tab], t: V, d: V) -> F8 {
        let (t, d) = (t.words(), d.words());
        F8::from_fn(|i| tab[t[i] as usize].v[d[i] as usize])
    }
    pub fn acc0() -> Acc {
        plane0()
    }
    pub fn prepare(a: F8) -> F8 {
        a
    }
    pub fn transposed(w: &[u64; 8]) -> [u64; 8] {
        *w
    }
    pub fn scatter(s: &mut Plane, a: F8, t: &[u64; 8]) {
        for (m, a) in t.iter().zip(a.un()) {
            add_masked(s, *m, F8::all(&a));
        }
    }
    pub fn finish(_: &mut Plane) {}
    pub fn gather(s: &mut Acc, m: &Plane, w: &[u64; 8]) {
        for n in 0..8 {
            for g in 0..8 {
                s[n] = s[n].add(m[g].mask((w[n] >> (8 * g)) as u8));
            }
        }
    }
    pub fn gathered(s: &Acc) -> F8 {
        F8::from_fn(|n| s[n].un().iter().fold(F::ZERO, |a, b| a + *b))
    }
}
