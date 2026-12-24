//! `Keccak-p[1600, 12]` on one state: rounds 12 to 23 of `Keccak-f[1600]` (FIPS 202), named p12 in
//! aggregate-proof-system.md, section 2, with the tables that the circuits read.
/// The round constants of `Keccak-f[1600]`, rounds 0 to 23.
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
/// The rotation of lane x + 5 y.
pub const RHO: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
/// The lane to which pi moves lane l = x + 5 y: y + 5 ((2 x + 3 y) mod 5).
pub const fn pi(l: usize) -> usize {
    let (x, y) = (l % 5, l / 5);
    y + 5 * ((2 * x + 3 * y) % 5)
}
/// Words of a digest: 7 in the wide builds, 4 in the others.
pub const HW: usize = if cfg!(feature = "wide") { 7 } else { 4 };
/// A digest of the inner hash.
pub type Digest = [u64; HW];

/// Twelve rounds of `Keccak-f[1600]` on one state: rounds 12 to 23 if half is 1, rounds 0 to 11 if half is 0.
#[inline]
pub fn half_rounds(a: [u64; 25], half: usize) -> [u64; 25] {
    crate::outer::keccak8::half_rounds_one(a, half)
}
/// p12 of aggregate-proof-system.md, section 2.
#[inline]
pub fn p12(a: [u64; 25]) -> [u64; 25] {
    half_rounds(a, 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One round of `Keccak-f[1600]` as FIPS 202 defines it: theta, rho, pi, chi and iota.
    fn round_plain(a: [u64; 25], rc: u64) -> [u64; 25] {
        let c: [u64; 5] = core::array::from_fn(|x| (0..5).fold(0, |s, y| s ^ a[x + 5 * y]));
        let mut b = [0u64; 25];
        for l in 0..25 {
            let x = l % 5;
            b[pi(l)] = (a[l] ^ c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1)).rotate_left(RHO[l]);
        }
        let mut o: [u64; 25] =
            core::array::from_fn(|l| b[l] ^ (!b[l / 5 * 5 + (l + 1) % 5] & b[l / 5 * 5 + (l + 2) % 5]));
        o[0] ^= rc;
        o
    }

    #[test]
    fn rounds_as_fips_202() {
        let s: [u64; 25] = core::array::from_fn(|i| (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        assert_eq!(half_rounds(s, 0), (0..12).fold(s, |a, r| round_plain(a, RC[r])));
        assert_eq!(p12(s), (12..24).fold(s, |a, r| round_plain(a, RC[r])));
    }

    /// Lane 0 of `Keccak-f[1600]` on the zero state, a known answer of the Keccak team.
    #[test]
    fn keccak_f_of_zero() {
        assert_eq!(p12(half_rounds([0; 25], 0))[0], 0xf1258f7940e1dde7);
    }
}
