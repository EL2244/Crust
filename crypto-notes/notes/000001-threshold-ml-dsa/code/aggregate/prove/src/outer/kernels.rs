//! Kernels of the Keccak layers' prover: the linear part of a round on eight states, and sums of field elements over
//! the set bits of words, by the processor's affine byte maps.
use crate::outer::field::*;

use std::sync::OnceLock;

use crate::outer::keccak;

use crate::outer::simd::*;

use aggregate_simd::isa::*;

/// The sum of `l[z]` over the set bits z of x.
pub(crate) fn fold_bits(l: &[E], x: u64) -> E {
    (0..64).filter(|z| x >> z & 1 == 1).map(|z| l[z]).sum()
}

/// a + b + c.
#[inline(always)]
pub(crate) fn x3(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
    _mm512_ternarylogic_epi64::<0x96>(a, b, c)
}

/// a + b.
#[inline(always)]
pub(crate) fn x2(a: __m512i, b: __m512i) -> __m512i {
    _mm512_xor_si512(a, b)
}

// Calls the macro for each lane, 0 to 24.
macro_rules! lanes {
    ($m:ident) => {
        $m!(0);
        $m!(1);
        $m!(2);
        $m!(3);
        $m!(4);
        $m!(5);
        $m!(6);
        $m!(7);
        $m!(8);
        $m!(9);
        $m!(10);
        $m!(11);
        $m!(12);
        $m!(13);
        $m!(14);
        $m!(15);
        $m!(16);
        $m!(17);
        $m!(18);
        $m!(19);
        $m!(20);
        $m!(21);
        $m!(22);
        $m!(23);
        $m!(24);
    };
}

/// Theta, rho and pi on eight states.
#[inline(always)]
pub(crate) fn linear8(a: &[__m512i; 25]) -> [__m512i; 25] {
    let c: [__m512i; 5] =
        crate::outer::arr::from_fn(|x| x3(x3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]));
    let r: [__m512i; 5] = crate::outer::arr::from_fn(|x| _mm512_rol_epi64::<1>(c[x]));
    let mut b = [_mm512_setzero_si512(); 25];
    macro_rules! one {
        ($l:expr) => {
            b[keccak::pi($l)] =
                _mm512_rol_epi64::<{ keccak::RHO[$l] as i32 }>(x3(a[$l], c[($l + 4) % 5], r[($l + 1) % 5]));
        };
    }
    lanes!(one);
    b
}

/// A 512-bit register.
pub(crate) type Z = __m512i;

fn z(a: [u64; 8]) -> Z {
    K8::from_array(a).0
}

/// Byte permutations of a register.
pub(crate) struct Tables {
    /// Transposes each block of 8 by 8 bytes.
    pub tr: Z,
    /// Transposes each block and reverses its rows.
    trrev: Z,
}

/// The permutations, computed once.
pub(crate) fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let perm = |f: &dyn Fn(usize, usize) -> usize| {
            z(crate::outer::arr::from_fn(|k| (0..8).fold(0u64, |a, j| a | (f(k, j) as u64) << (8 * j))))
        };
        Tables { tr: perm(&|k, j| 8 * j + k), trrev: perm(&|k, j| 8 * (7 - j) + k) }
    })
}

/// The affine byte map m applied to x.
#[inline(always)]
fn aff(x: Z, m: Z) -> Z {
    _mm512_gf2p8affine_epi64_epi8::<0>(x, m)
}

/// Word k at p, in each lane.
///
/// # Safety
/// p points to at least k + 1 readable words.
#[inline(always)]
unsafe fn bc(p: *const Z, k: usize) -> Z {
    // SAFETY: the caller's duty keeps word k inside the block that p points into.
    unsafe { _mm512_set1_epi64(*(p as *const i64).add(k)) }
}

/// The eight words of w from i, unchecked in a release build.
///
/// # Safety
/// i + 8 <= w.len().
#[inline(always)]
pub(crate) unsafe fn ld(w: &[u64], i: usize) -> Z {
    // SAFETY: by the caller's duty the 64 bytes read lie inside w; an unaligned load needs no alignment.
    unsafe {
        debug_assert!(i + 8 <= w.len());
        _mm512_loadu_si512(w.as_ptr().add(i) as *const _)
    }
}

/// Keeps values staged in memory, so that broadcasts come from loads and not from shuffles.
#[inline(always)]
pub(crate) fn fence<T>(p: *mut T) {
    // SAFETY: the assembly is empty and touches no memory, register or flag.
    unsafe { core::arch::asm!("/* {0} */", in(reg) p, options(nostack, preserves_flags)) }
}

/// The affine byte maps of the map from a word to scale times the sum of `l[z]` over its set bits z; entry [k][limb].
pub(crate) fn fold_mats(l: &[E8], scale: E) -> [[Z; ED]; 8] {
    let tb = tables();
    let s = E8::splat(scale);
    crate::outer::arr::from_fn(|k| {
        let v = l[k] * s;
        crate::outer::arr::from_fn(|i| {
            aff(_mm512_set1_epi64(0x0102040810204080), _mm512_permutexvar_epi8(tb.trrev, v.0[i].0))
        })
    })
}

/// The map of fold_mats on the eight words at src. Words and limbs are in transposed bytes (Tables::tr).
///
/// # Safety
/// src points to at least eight readable words.
#[inline(always)]
pub(crate) unsafe fn fold_word(src: *const Z, m: &[[Z; ED]; 8]) -> [Z; ED] {
    // SAFETY: bc reads words 0 to 7 at src, which the caller's duty allows.
    unsafe {
        let i: [Z; 8] = crate::outer::arr::from_fn(|k| bc(src, k));
        crate::outer::arr::from_fn(|l| {
            let f = |k: usize| aff(i[k], m[k][l]);
            x2(x3(x3(x3(f(0), f(1), f(2)), f(3), f(4)), f(5), f(6)), f(7))
        })
    }
}

/// Replaces each element by its inverse, with one inversion in all. No element is zero.
pub(crate) fn batch_inv(v: &mut [E]) {
    let mut pre = Vec::with_capacity(v.len());
    let mut p = E::ONE;
    for &x in v.iter() {
        pre.push(p);
        p *= x
    }
    p = p.inv();
    for (x, &q) in v.iter_mut().zip(&pre).rev() {
        let y = p * q;
        p *= *x;
        *x = y
    }
}
