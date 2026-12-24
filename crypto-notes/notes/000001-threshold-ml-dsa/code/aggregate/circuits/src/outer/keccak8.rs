//! `Keccak-p[1600, 12]` on eight states at once, and on one state in 128-bit registers.
//!
//! In p12x8 lane l of the state is one register whose eight words are lane l of the eight states.
use crate::outer::keccak::RC;
use crate::outer::simd::K8;
use aggregate_simd::isa::*;

/// A 512-bit register.
pub type Z = __m512i;
/// a XOR b XOR c.
#[inline(always)]
fn x3(a: Z, b: Z, c: Z) -> Z {
    _mm512_ternarylogic_epi64::<0x96>(a, b, c)
}
/// The chi of one lane: a XOR (NOT b AND c).
#[inline(always)]
fn chi(a: Z, b: Z, c: Z) -> Z {
    _mm512_ternarylogic_epi64::<0xd2>(a, b, c)
}

// Output plane y of a round. Each (x, l, rot) names the lane l that pi sends to (x, y) and its rotation RHO[l]; b is
// theta, rho and pi of the plane, and o takes chi of b.
macro_rules! plane {
    ($o:ident, $a:ident, $c:ident, $r:ident, $y:expr, $(($x:expr, $l:expr, $rot:expr)),*) => {{
        let b = [$( _mm512_rol_epi64::<$rot>(x3($a[$l], $c[($l % 5 + 4) % 5], $r[($l % 5 + 1) % 5])) ),*];
        $( $o[5 * $y + $x] = chi(b[$x], b[($x + 1) % 5], b[($x + 2) % 5]); )*
    }};
}

/// One round on eight states: theta, rho, pi and chi, then rc added to lane 0.
#[inline(always)]
pub fn round8(a: &[Z; 25], rc: u64) -> [Z; 25] {
    let c: [Z; 5] = crate::outer::arr::from_fn(|x| x3(x3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]));
    let r: [Z; 5] = crate::outer::arr::from_fn(|x| _mm512_rol_epi64::<1>(c[x]));
    let mut o = [_mm512_setzero_si512(); 25];
    plane!(o, a, c, r, 0, (0, 0, 0), (1, 6, 44), (2, 12, 43), (3, 18, 21), (4, 24, 14));
    plane!(o, a, c, r, 1, (0, 3, 28), (1, 9, 20), (2, 10, 3), (3, 16, 45), (4, 22, 61));
    plane!(o, a, c, r, 2, (0, 1, 1), (1, 7, 6), (2, 13, 25), (3, 19, 8), (4, 20, 18));
    plane!(o, a, c, r, 3, (0, 4, 27), (1, 5, 36), (2, 11, 10), (3, 17, 15), (4, 23, 56));
    plane!(o, a, c, r, 4, (0, 2, 62), (1, 8, 55), (2, 14, 39), (3, 15, 41), (4, 21, 2));
    o[0] = _mm512_xor_si512(o[0], _mm512_set1_epi64(rc as i64));
    o
}

/// p12 on eight states.
#[inline(always)]
pub fn p12x8(s: [K8; 25]) -> [K8; 25] {
    // SAFETY: K8 is a transparent wrapper of Z, so [K8; 25] and [Z; 25] have one layout and every bit pattern is a
    // value of both.
    unsafe {
        let mut a: [Z; 25] = core::mem::transmute(s);
        a = round8(&a, RC[12]);
        let mut t = 13;
        while t < 23 {
            a = round8(&a, RC[t]);
            a = round8(&a, RC[t + 1]);
            t += 2;
        }
        a = round8(&a, RC[23]);
        core::mem::transmute(a)
    }
}

/// Twelve rounds of one state in 128-bit registers: rounds 12 to 23 if half is 1, rounds 0 to 11 if half is 0.
#[inline]
pub fn half_rounds_one(s: [u64; 25], half: usize) -> [u64; 25] {
    macro_rules! pl {
        ($o:ident, $a:ident, $c:ident, $r:ident, $y:expr, $(($x:expr, $l:expr, $rot:expr)),*) => {{
            let b = [$( _mm_rol_epi64::<$rot>(_mm_ternarylogic_epi64::<0x96>($a[$l], $c[($l % 5 + 4) % 5], $r[($l % 5 + 1) % 5])) ),*];
            $( $o[5 * $y + $x] = _mm_ternarylogic_epi64::<0xd2>(b[$x], b[($x + 1) % 5], b[($x + 2) % 5]); )*
        }};
    }
    /// One round of one state in 128-bit registers.
    #[inline(always)]
    fn round(a: &[__m128i; 25], rc: u64) -> [__m128i; 25] {
        let c: [__m128i; 5] = crate::outer::arr::from_fn(|x| {
            _mm_ternarylogic_epi64::<0x96>(
                _mm_ternarylogic_epi64::<0x96>(a[x], a[x + 5], a[x + 10]),
                a[x + 15],
                a[x + 20],
            )
        });
        let r: [__m128i; 5] = crate::outer::arr::from_fn(|x| _mm_rol_epi64::<1>(c[x]));
        let mut o = [_mm_setzero_si128(); 25];
        pl!(o, a, c, r, 0, (0, 0, 0), (1, 6, 44), (2, 12, 43), (3, 18, 21), (4, 24, 14));
        pl!(o, a, c, r, 1, (0, 3, 28), (1, 9, 20), (2, 10, 3), (3, 16, 45), (4, 22, 61));
        pl!(o, a, c, r, 2, (0, 1, 1), (1, 7, 6), (2, 13, 25), (3, 19, 8), (4, 20, 18));
        pl!(o, a, c, r, 3, (0, 4, 27), (1, 5, 36), (2, 11, 10), (3, 17, 15), (4, 23, 56));
        pl!(o, a, c, r, 4, (0, 2, 62), (1, 8, 55), (2, 14, 39), (3, 15, 41), (4, 21, 2));
        o[0] = _mm_xor_si128(o[0], _mm_cvtsi64_si128(rc as i64));
        o
    }
    let mut a = crate::outer::arr::map(s, |x| _mm_cvtsi64_si128(x as i64));
    for t in 0..6 {
        a = round(&a, RC[12 * half + 2 * t]);
        a = round(&a, RC[12 * half + 2 * t + 1]);
    }
    crate::outer::arr::map(a, |x| _mm_cvtsi128_si64(x) as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eight_states_as_one() {
        let s: [[u64; 25]; 8] = core::array::from_fn(|k| {
            core::array::from_fn(|l| ((8 * l + k) as u64).wrapping_mul(0xd6e8_feb8_6659_fd93))
        });
        let out = p12x8(core::array::from_fn(|l| K8::from_array(core::array::from_fn(|k| s[k][l]))));
        for k in 0..8 {
            let one: [u64; 25] = core::array::from_fn(|l| out[l].to_array()[k]);
            assert_eq!(one, crate::outer::keccak::p12(s[k]));
        }
    }
}
