//! Inputs of the affine map over GF(2) that random draws seldom reach: repeated matrices and transposes.
use crate::common::*;
use aggregate_simd::emu as E;
use aggregate_simd::emu::__m512i;

/// Iterations for each immediate.
const ITERS: usize = 4000;

/// The real instruction.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,gfni")]
fn real_affine<const B: i32>(x: __m512i, a: __m512i) -> __m512i {
    core::arch::x86_64::_mm512_gf2p8affine_epi64_epi8::<B>(x, a)
}
/// Never called: real() is false on this target.
///
/// # Safety
///
/// None to uphold; it is unsafe only so that its callers are written the same way on every target.
#[cfg(not(target_arch = "x86_64"))]
unsafe fn real_affine<const B: i32>(_x: __m512i, _a: __m512i) -> __m512i {
    unreachable!("no real instruction on this target")
}
/// Whether this CPU has the features real_affine is compiled with.
pub fn real() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        std::is_x86_feature_detected!("avx512f") && std::is_x86_feature_detected!("gfni")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

fn affine<const B: i32>(h: &mut Fnv, real: bool, rng: &mut Rng) {
    for i in 0..ITERS {
        let m = [rng.next(), rng.next()];
        let mut q = [0u64; 8];
        for j in 0..8 {
            q[j] = match i % 3 {
                0 => m[0],
                1 => m[j / 4],
                _ => {
                    if j == rng.below(8) as usize {
                        m[1]
                    } else {
                        m[0]
                    }
                }
            };
        }
        let a: __m512i = cast(q);
        let x: __m512i = draw(rng);
        let e = E::_mm512_gf2p8affine_epi64_epi8::<B>(x, a);
        h.put(&bytes(&e));
        if real {
            // SAFETY: real is true only when real() found avx512f and gfni, the features real_affine is compiled with.
            let r = unsafe { real_affine::<B>(x, a) };
            assert_eq!(bytes(&r), bytes(&e), "B={B} matrices {q:x?} x={:x?}", bytes(&x));
        }
    }
}
pub fn affine_broadcast_matrices(real: bool) -> u128 {
    let (mut h, mut rng) = (Fnv::new(), Rng::new(seed0("affine_broadcast_matrices")));
    affine::<0>(&mut h, real, &mut rng);
    affine::<0x63>(&mut h, real, &mut rng);
    affine::<0xff>(&mut h, real, &mut rng);
    affine::<0x5a>(&mut h, real, &mut rng);
    h.0
}

/// GF2P8AFFINEQB with x = 0x8040201008040201 or 0x0102040810204080 in every quadword (8 by 8 bit transposes, which the
/// AVX2 emulation recognises), and with one quadword of x changed so that the recognition must fail.
fn transpose<const B: i32>(h: &mut Fnv, real: bool, rng: &mut Rng) {
    for i in 0..ITERS {
        let c = if i % 2 == 0 { 0x8040_2010_0804_0201u64 } else { 0x0102_0408_1020_4080 };
        let mut q = [c; 8];
        if i % 5 == 4 {
            q[rng.below(8) as usize] ^= 1 << rng.below(64);
        }
        let x: __m512i = cast(q);
        let a: __m512i = draw(rng);
        let e = E::_mm512_gf2p8affine_epi64_epi8::<B>(x, a);
        h.put(&bytes(&e));
        if real {
            // SAFETY: real is true only when real() found avx512f and gfni, the features real_affine is compiled with.
            let r = unsafe { real_affine::<B>(x, a) };
            assert_eq!(bytes(&r), bytes(&e), "B={B} x={q:x?} a={:x?}", bytes(&a));
        }
    }
}
pub fn affine_transpose_constants(real: bool) -> u128 {
    let (mut h, mut rng) = (Fnv::new(), Rng::new(seed0("affine_transpose_constants")));
    transpose::<0>(&mut h, real, &mut rng);
    transpose::<0x5a>(&mut h, real, &mut rng);
    h.0
}
