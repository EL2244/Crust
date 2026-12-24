//! The rounds of SHA-256 and SHA-512 (FIPS 180-4, 6.2.2 and 6.4.2) on the lanes of a 512-bit register.
use std::arch::x86_64::*;

type Z = __m512i;

/// what depends on the word size: addition, the functions of 4.1.2 or 4.1.3, and the constants of 4.2
pub trait Word {
    unsafe fn add(x: Z, y: Z) -> Z;
    unsafe fn big_sigma0(x: Z) -> Z;
    unsafe fn big_sigma1(x: Z) -> Z;
    unsafe fn small_sigma0(x: Z) -> Z;
    unsafe fn small_sigma1(x: Z) -> Z;
    /// K_t in all lanes
    unsafe fn k(t: usize) -> Z;
}

/// Implements Word from the intrinsics of one lane size and the rotation and shift amounts.
macro_rules! word {
    ($name:ident: $add:ident $rotr:ident $shr:ident, |$t:ident| $k:expr,
     big [$a0:literal $a1:literal $a2:literal] [$e0:literal $e1:literal $e2:literal],
     small [$p0:literal $p1:literal $p2:literal] [$q0:literal $q1:literal $q2:literal]) => {
        struct $name;
        impl $crate::sha2::Word for $name {
            #[inline(always)]
            unsafe fn add(x: Z, y: Z) -> Z {
                $add(x, y)
            }
            #[inline(always)]
            unsafe fn big_sigma0(x: Z) -> Z {
                $crate::sha2::parity($rotr::<$a0>(x), $rotr::<$a1>(x), $rotr::<$a2>(x))
            }
            #[inline(always)]
            unsafe fn big_sigma1(x: Z) -> Z {
                $crate::sha2::parity($rotr::<$e0>(x), $rotr::<$e1>(x), $rotr::<$e2>(x))
            }
            #[inline(always)]
            unsafe fn small_sigma0(x: Z) -> Z {
                $crate::sha2::parity($rotr::<$p0>(x), $rotr::<$p1>(x), $shr::<$p2>(x))
            }
            #[inline(always)]
            unsafe fn small_sigma1(x: Z) -> Z {
                $crate::sha2::parity($rotr::<$q0>(x), $rotr::<$q1>(x), $shr::<$q2>(x))
            }
            #[inline(always)]
            unsafe fn k($t: usize) -> Z {
                $k
            }
        }
    };
}
pub(crate) use word;

/// Writes the body out once for each t in lo..hi (hi <= 80), with t a constant, so that every index below is known when compiling.
macro_rules! unrolled {
    (for $t:ident in $lo:literal..$hi:literal $body:block) => {
        $crate::sha2::unrolled!(@tens $t $lo $hi $body; 0 10 20 30 40 50 60 70)
    };
    (@tens $t:ident $lo:literal $hi:literal $body:block; $($ten:literal)*) => {
        $($crate::sha2::unrolled!(@ones $t $lo $hi $body, $ten; 0 1 2 3 4 5 6 7 8 9);)*
    };
    (@ones $t:ident $lo:literal $hi:literal $body:block, $ten:literal; $($one:literal)*) => {
        $(if $lo <= $ten + $one && $ten + $one < $hi {
            let $t: usize = $ten + $one;
            $body
        })*
    };
}
pub(crate) use unrolled;

// The truth tables below take x, y, z as 0xf0, 0xcc, 0xaa.
#[inline(always)]
pub unsafe fn parity(x: Z, y: Z, z: Z) -> Z {
    _mm512_ternarylogic_epi64::<{ 0xf0 ^ 0xcc ^ 0xaa }>(x, y, z)
}
#[inline(always)]
unsafe fn ch(x: Z, y: Z, z: Z) -> Z {
    _mm512_ternarylogic_epi64::<{ 0xf0 & 0xcc ^ !0xf0 & 0xaa }>(x, y, z)
}
#[inline(always)]
unsafe fn maj(x: Z, y: Z, z: Z) -> Z {
    _mm512_ternarylogic_epi64::<{ 0xf0 & 0xcc ^ 0xf0 & 0xaa ^ 0xcc & 0xaa }>(x, y, z)
}

/// Round t, given W_t + K_t. Nothing moves: a..h of round t are v[-t], v[1 - t], .., v[7 - t], with indices modulo 8.
/// The new a replaces h and the new e replaces d.
#[inline(always)]
pub unsafe fn round<W: Word>(v: &mut [Z; 8], t: usize, wk: Z) {
    let at = |i: usize| (i + 8 - t % 8) % 8;
    let (a, b, c, d) = (v[at(0)], v[at(1)], v[at(2)], v[at(3)]);
    let (e, f, g, h) = (v[at(4)], v[at(5)], v[at(6)], v[at(7)]);
    let t1 = W::add(W::add(W::add(h, wk), ch(e, f, g)), W::big_sigma1(e));
    let t2 = W::add(W::big_sigma0(a), maj(a, b, c));
    v[at(3)] = W::add(d, t1);
    v[at(7)] = W::add(t1, t2);
}

/// Round t on a message schedule of which w holds the last sixteen words, W_i in w[i % 16]. From t = 16 on, W_t replaces W_(t-16).
#[inline(always)]
pub unsafe fn step<W: Word>(v: &mut [Z; 8], w: &mut [Z; 16], t: usize) {
    if t >= 16 {
        let back = |i: usize| w[(t - i) % 16];
        w[t % 16] = W::add(W::add(back(16), W::small_sigma0(back(15))), W::add(back(7), W::small_sigma1(back(2))));
    }
    round::<W>(v, t, W::add(w[t % 16], W::k(t)));
}

/// the end of a compression: adds the working variables to the chaining value
#[inline(always)]
pub unsafe fn feed<W: Word>(h: &mut [Z; 8], v: &[Z; 8]) {
    for i in 0..8 {
        h[i] = W::add(h[i], v[i]);
    }
}
