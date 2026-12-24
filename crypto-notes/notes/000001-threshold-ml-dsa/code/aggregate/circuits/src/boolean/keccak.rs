//! FIPS 202's `Keccak-p[1600, nr]`, the last `nr` rounds of `Keccak-f[1600]`, on eight states at once.
//! For one state the file gives only the linear layer of a round. The units of the slot circuit compute it
//! (specs/aggregate-inner-proof.md, section 2). The closing
//! rounds weigh its steps by `RC`, `RHO` and pi (specs/aggregate-inner-proof.md, section 8). The inner hash
//! `p12` is its twelve-round form (specs/aggregate-proof-system.md, section 2). Lane x + 5 y of a state has
//! index `x + 5 * y`, and state l sits in 64-bit lane l of each vector `V`.
use crate::boolean::simd::*;
use aggregate_simd::isa::*;
/// The round constants of `Keccak-f[1600]`, one for each of its 24 rounds (FIPS 202, iota).
pub const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];
/// The rotation offset of lane x + 5 y (FIPS 202, rho).
pub const RHO: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
/// `PI_SRC[i]` is the lane that pi moves to lane `i`.
/// It inverts pi(x + 5 y) = y + 5 ((2 x + 3 y) mod 5).
pub const PI_SRC: [usize; 25] = {
    let mut t = [0; 25];
    let mut x = 0;
    while x < 5 {
        let mut y = 0;
        while y < 5 {
            t[y + 5 * ((2 * x + 3 * y) % 5)] = x + 5 * y;
            y += 1;
        }
        x += 1;
    }
    t
};
/// Builds lane `i` of pi, rho and theta on one state: `a[s] ^ d[s % 5]` rotated by `RHO[s]`, for
/// `s = PI_SRC[i]`.
macro_rules! lin { ($a:ident, $d:ident; $($i:literal)*) => { [$( ($a[PI_SRC[$i]] ^ $d[PI_SRC[$i] % 5]).rotate_left(RHO[PI_SRC[$i]]) ),*] } }
/// Applies the linear layer of a round, theta then rho then pi, to one state.
#[inline(always)]
pub fn linear(a: &[u64; 25]) -> [u64; 25] {
    let col = |x: usize| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    let c = [col(0), col(1), col(2), col(3), col(4)];
    let dx = |x: usize| c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
    let d = [dx(0), dx(1), dx(2), dx(3), dx(4)];
    lin!(a, d; 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24)
}
/// Builds lane `i` of pi, rho and theta on eight states, from the column sums `c` and their rotations `r`.
macro_rules! lin8 { ($a:ident, $c:ident, $r:ident; $($i:literal)*) => { [$( _mm512_rol_epi64::<{ RHO[PI_SRC[$i]] as i32 }>(xor3($a[PI_SRC[$i]], $c[(PI_SRC[$i] + 4) % 5], $r[(PI_SRC[$i] + 1) % 5])) ),*] } }
/// Builds the five column sums of theta on eight states.
macro_rules! col8 { ($a:ident; $($x:literal)*) => { [$( xor3(xor3($a[$x], $a[$x + 5], $a[$x + 10]), $a[$x + 15], $a[$x + 20]) ),*] } }
/// Applies chi to the rows of eight states: each lane becomes `a ^ (!b & c)`, which truth table `0xD2`
/// encodes.
macro_rules! chi8 { ($b:ident; $($y:literal)*) => { [$(
    _mm512_ternarylogic_epi64::<0xD2>($b[5 * $y], $b[5 * $y + 1], $b[5 * $y + 2]),
    _mm512_ternarylogic_epi64::<0xD2>($b[5 * $y + 1], $b[5 * $y + 2], $b[5 * $y + 3]),
    _mm512_ternarylogic_epi64::<0xD2>($b[5 * $y + 2], $b[5 * $y + 3], $b[5 * $y + 4]),
    _mm512_ternarylogic_epi64::<0xD2>($b[5 * $y + 3], $b[5 * $y + 4], $b[5 * $y]),
    _mm512_ternarylogic_epi64::<0xD2>($b[5 * $y + 4], $b[5 * $y], $b[5 * $y + 1]),
)*] } }
/// Applies the linear layer of a round, theta then rho then pi, to eight states at once.
#[inline(always)]
pub fn linear8(a: &[V; 25]) -> [V; 25] {
    let c: [V; 5] = col8!(a; 0 1 2 3 4);
    let r: [V; 5] = [
        _mm512_rol_epi64::<1>(c[0]),
        _mm512_rol_epi64::<1>(c[1]),
        _mm512_rol_epi64::<1>(c[2]),
        _mm512_rol_epi64::<1>(c[3]),
        _mm512_rol_epi64::<1>(c[4]),
    ];
    lin8!(a, c, r; 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24)
}
/// Runs one round with round constant `rc` on eight states at once.
#[inline(always)]
pub fn round8(a: &[V; 25], rc: u64) -> [V; 25] {
    let b = linear8(a);
    let mut o: [V; 25] = chi8!(b; 0 1 2 3 4);
    o[0] = xor(o[0], splat(rc));
    o
}
/// Runs one round as `round8` does, but adds `rc` only at the bits set in the mask `km`.
/// A state whose lane of `km` is zero gets no round constant.
#[inline(always)]
pub fn round8m(a: &[V; 25], rc: u64, km: V) -> [V; 25] {
    let b = linear8(a);
    let mut o: [V; 25] = chi8!(b; 0 1 2 3 4);
    o[0] = xor(o[0], _mm512_and_si512(splat(rc), km));
    o
}
/// Runs the last `nr` rounds of `Keccak-f[1600]` on eight states in place.
/// The value of `nr` must be at most 24.
#[inline(always)]
pub fn keccak_p8(a: &mut [V; 25], nr: usize) {
    for r in 24 - nr..24 {
        *a = round8(a, RC[r]);
    }
}
