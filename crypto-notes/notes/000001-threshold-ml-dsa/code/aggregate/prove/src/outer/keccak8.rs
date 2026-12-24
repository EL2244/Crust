//! A search for grinding nonces, with the eight-way Keccak of the circuits crate's module of the same name.
pub use circuits::outer::keccak8::*;

use crate::outer::keccak::RC;
use crate::outer::keccak::RHO;

use crate::outer::simd::K8;

use aggregate_simd::isa::*;

/// Lane 0 of p12 for runs of nonces written into one lane of a fixed state (aggregate-proof-system.md, section 2,
/// Grind).
///
/// The states differ in that lane alone, so the first round's theta, rho and pi are a constant plus the nonce's share:
/// the nonce reaches its own lane, and through theta's column sums every lane of the next column (as itself) and of the
/// column before (rotated by one). Only lane 0 of the last round is computed.
#[derive(Clone)]
pub struct Grind8 {
    // The constant part of each lane after pi, at index pi(l) for source lane l.
    k: [K8; 25],
    // The rotation of the nonce that reaches that lane.
    r: [K8; 25],
    // In the nonce's column: all ones for the nonce's own lane, zero for the others. Not read in other columns.
    m: [K8; 25],
    col: usize,
}

impl Grind8 {
    /// The search for nonces in lane pos of the state s.
    pub fn new(s: &[u64; 25], pos: usize) -> Grind8 {
        assert!(pos < 25);
        let mut z = *s;
        z[pos] = 0;
        let c: [u64; 5] = crate::outer::arr::from_fn(|x| z[x] ^ z[x + 5] ^ z[x + 10] ^ z[x + 15] ^ z[x + 20]);
        let col = pos % 5;
        let (mut k, mut r, mut m) = ([K8::zero(); 25], [K8::zero(); 25], [K8::zero(); 25]);
        for l in 0..25 {
            let x = l % 5;
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            let j = crate::outer::keccak::pi(l);
            k[j] = K8::splat((z[l] ^ d).rotate_left(RHO[l]));
            r[j] = K8::splat(((RHO[l] + (x == (col + 4) % 5) as u32) % 64) as u64);
            m[j] = K8::splat(if x != col || l == pos { u64::MAX } else { 0 });
        }
        Grind8 { k, r, m, col }
    }
    /// The least n in from..from + count for which lane 0 of the result, masked, is zero; count is a multiple of 8.
    pub fn first(&self, mask: u64, from: u64, count: u64) -> Option<u64> {
        match self.col {
            0 => self.scan::<0>(mask, from, count),
            1 => self.scan::<1>(mask, from, count),
            2 => self.scan::<2>(mask, from, count),
            3 => self.scan::<3>(mask, from, count),
            _ => self.scan::<4>(mask, from, count),
        }
    }
    #[inline(always)]
    fn scan<const COL: usize>(&self, mask: u64, from: u64, count: u64) -> Option<u64> {
        assert!(count.is_multiple_of(8));
        let (eight, m) = (_mm512_set1_epi64(8), _mm512_set1_epi64(mask as i64));
        let mut n =
            _mm512_add_epi64(_mm512_set1_epi64(from as i64), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7));
        let mut at = 0;
        while at < count {
            let mut a = self.first_round::<COL>(n);
            let mut t = 13;
            while t < 23 {
                a = round8(&a, RC[t]);
                a = round8(&a, RC[t + 1]);
                t += 2;
            }
            a = round8(&a, RC[23]);
            let hit = _mm512_testn_epi64_mask(a[0], m);
            if hit != 0 {
                return Some(from.wrapping_add(at + hit.trailing_zeros() as u64));
            }
            n = _mm512_add_epi64(n, eight);
            at += 8;
        }
        None
    }
    /// The first of the twelve rounds, with round constant `RC[12]`, for the nonces n.
    #[inline(always)]
    fn first_round<const COL: usize>(&self, n: Z) -> [Z; 25] {
        let (k, r, m) = (&self.k, &self.r, &self.m);
        macro_rules! lane {
            ($j:literal) => {
                match source_column(COL, $j) {
                    Reach::Own => {
                        _mm512_ternarylogic_epi64::<0x78>(k[$j].0, _mm512_rolv_epi64(n, r[$j].0), m[$j].0)
                    }
                    Reach::Neighbour => _mm512_xor_si512(k[$j].0, _mm512_rolv_epi64(n, r[$j].0)),
                    Reach::None => k[$j].0,
                }
            };
        }
        let b = [
            lane!(0),
            lane!(1),
            lane!(2),
            lane!(3),
            lane!(4),
            lane!(5),
            lane!(6),
            lane!(7),
            lane!(8),
            lane!(9),
            lane!(10),
            lane!(11),
            lane!(12),
            lane!(13),
            lane!(14),
            lane!(15),
            lane!(16),
            lane!(17),
            lane!(18),
            lane!(19),
            lane!(20),
            lane!(21),
            lane!(22),
            lane!(23),
            lane!(24),
        ];
        macro_rules! row {
            ($y:literal) => {
                [
                    _mm512_ternarylogic_epi64::<0xd2>(b[5 * $y], b[5 * $y + 1], b[5 * $y + 2]),
                    _mm512_ternarylogic_epi64::<0xd2>(b[5 * $y + 1], b[5 * $y + 2], b[5 * $y + 3]),
                    _mm512_ternarylogic_epi64::<0xd2>(b[5 * $y + 2], b[5 * $y + 3], b[5 * $y + 4]),
                    _mm512_ternarylogic_epi64::<0xd2>(b[5 * $y + 3], b[5 * $y + 4], b[5 * $y]),
                    _mm512_ternarylogic_epi64::<0xd2>(b[5 * $y + 4], b[5 * $y], b[5 * $y + 1]),
                ]
            };
        }
        let [r0, r1, r2, r3, r4] = [row!(0), row!(1), row!(2), row!(3), row!(4)];
        let mut a = [
            r0[0], r0[1], r0[2], r0[3], r0[4], r1[0], r1[1], r1[2], r1[3], r1[4], r2[0], r2[1], r2[2], r2[3],
            r2[4], r3[0], r3[1], r3[2], r3[3], r3[4], r4[0], r4[1], r4[2], r4[3], r4[4],
        ];
        a[0] = _mm512_xor_si512(a[0], _mm512_set1_epi64(RC[12] as i64));
        a
    }
}

/// How the nonce, in column col, reaches lane j after pi.
#[derive(PartialEq)]
enum Reach {
    /// It lies in the nonce's own column.
    Own,
    /// It lies in a column next to the nonce's.
    Neighbour,
    /// The nonce does not reach it.
    None,
}

/// Lane j after pi comes from the lane (x, y) with x = (3 (j / 5) + j) mod 5.
const fn source_column(col: usize, j: usize) -> Reach {
    let x = (3 * (j / 5) + j % 5) % 5;
    if x == col {
        Reach::Own
    } else if x == (col + 1) % 5 || x == (col + 4) % 5 {
        Reach::Neighbour
    } else {
        Reach::None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::keccak::p12;

    #[test]
    fn nonces_as_the_permutation() {
        let s: [u64; 25] = core::array::from_fn(|l| (l as u64 + 7).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        for pos in [0, 3, 7, 16, 22] {
            let g = Grind8::new(&s, pos);
            let plain = (40..40 + 512).find(|&n| {
                let mut t = s;
                t[pos] = n;
                p12(t)[0] & 0x1f == 0
            });
            assert_eq!(g.first(0x1f, 40, 512), plain);
        }
    }
}
