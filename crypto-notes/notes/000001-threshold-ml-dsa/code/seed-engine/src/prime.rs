//! Residues modulo P = 330 2^17 q + 1, and the field of P^6 elements.
use crate::Abort;
use crate::Set;
use mldsa::keccak::Stream;
use zeroize::DefaultIsZeroes;

/// P.
pub const P: u64 = 330 * (1 << 17) * 8380417 + 1;
/// 2^112 / P, rounded down.
const OVER: u128 = (1 << 112) / P as u128;
/// The greatest multiple of P up to 2^64. Strings from it on are refused.
pub const ROOM: u64 = (u64::MAX / P) * P;
/// X^6 equals this residue, which is no square and no cube.
pub(crate) const TWIST: u64 = 7;

/// x - P if this is not negative.
#[inline(always)]
fn once(x: u64) -> u64 {
    let y = x.wrapping_sub(P);
    y.wrapping_add(P & (y >> 63).wrapping_neg())
}

/// x mod P for x under 2^110.
#[inline(always)]
pub fn reduce(x: u128) -> u64 {
    let guess = (((x >> 47) as u64 as u128).wrapping_mul(OVER) >> 65) as u64;
    once(once((x as u64).wrapping_sub(guess.wrapping_mul(P))))
}

/// a + b.
#[inline(always)]
pub fn add(a: u64, b: u64) -> u64 {
    once(a.wrapping_add(b))
}

/// a - b.
#[inline(always)]
pub fn sub(a: u64, b: u64) -> u64 {
    once(a.wrapping_add(P).wrapping_sub(b))
}

/// a b.
#[inline(always)]
pub fn mul(a: u64, b: u64) -> u64 {
    reduce((a as u128).wrapping_mul(b as u128))
}

/// a^e, for a public e under 2^49.
pub fn power(a: u64, e: u64) -> u64 {
    let (mut out, mut square) = (1, a);
    for i in 0..49 {
        if (e >> i) & 1 == 1 {
            out = mul(out, square);
        }
        square = mul(square, square);
    }
    out
}

/// 1 / a, and 0 for 0.
pub fn inverse(a: u64) -> u64 {
    power(a, P - 2)
}

/// The first count coefficients of the sum over l of x_l(X) s_l(1 / X) modulo X^256 + 1, for up to 32 polynomials.
pub fn star(x: &[u64], s: &[u64], count: usize) -> Vec<u64> {
    let mut out = vec![0; count];
    for i in 0..count {
        let mut sum = 0u128;
        for l in 0..s.len() / 256 {
            let (x, s) = (&x[256 * l..256 * (l + 1)], &s[256 * l..256 * (l + 1)]);
            for b in 0..256 - i {
                sum = sum.wrapping_add((x[b + i] as u128).wrapping_mul(s[b] as u128));
            }
            for b in 256 - i..256 {
                sum = sum.wrapping_add((P.wrapping_sub(x[b + i - 256]) as u128).wrapping_mul(s[b] as u128));
            }
        }
        out[i] = reduce(sum);
    }
    out
}

/// The residue next to P r / 2^17 for r under 2^17, as P is 1 modulo 2^17.
#[inline(always)]
pub fn up(r: u64) -> u64 {
    (P >> 17).wrapping_mul(r).wrapping_add(r >> 16)
}

/// 2^41 r / P, rounded down, for r under P.
#[inline(always)]
pub fn down(r: u64) -> u64 {
    let guess = ((r as u128).wrapping_mul(OVER) >> 71) as u64;
    let rest = (r << 41).wrapping_sub(guess.wrapping_mul(P));
    guess.wrapping_add(1 ^ (rest.wrapping_sub(P) >> 63))
}

/// phi_U(j) modulo P.
pub fn phi(set: Set, j: usize) -> u64 {
    let (mut over, mut under) = (1, 1);
    for u in 0..32 {
        if (set >> u) & 1 == 1 {
            over = mul(over, sub(u + 1, j as u64 + 1));
            under = mul(under, u + 1);
        }
    }
    mul(over, inverse(under))
}

/// The weight of holder j in interpolation at 0 from the points of the panel.
pub fn lagrange(panel: Set, j: usize) -> u64 {
    inverse(phi(panel & !(1 << j), j))
}

/// Whether a string of eight bytes is taken. Time shows the answer.
#[inline(always)]
pub(crate) fn fits(x: u64) -> bool {
    ct::open(x < ROOM)
}

/// The next residue of a stream: the first string of eight bytes under ROOM, modulo P. Time shows how many were refused.
pub fn draw(s: &mut Stream) -> u64 {
    let (mut bytes, mut good) = ([0u8; 8], false);
    while !good {
        s.squeeze(&mut bytes);
        good = fits(u64::from_le_bytes(bytes));
    }
    reduce(u64::from_le_bytes(bytes) as u128)
}

/// An element of the field of P^6 elements, modulo X^6 - TWIST.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Six(pub [u64; 6]);

impl DefaultIsZeroes for Six {}

impl Six {
    /// Bytes of an element: six values of 49 bits.
    pub const BYTES: usize = 37;

    /// From six residues.
    pub fn of(v: &[u64]) -> Six {
        Six([v[0], v[1], v[2], v[3], v[4], v[5]])
    }

    /// a + b.
    pub fn plus(&self, b: &Six) -> Six {
        let mut out = self.0;
        for i in 0..6 {
            out[i] = add(out[i], b.0[i]);
        }
        Six(out)
    }

    /// a - b.
    pub fn minus(&self, b: &Six) -> Six {
        let mut out = self.0;
        for i in 0..6 {
            out[i] = sub(out[i], b.0[i]);
        }
        Six(out)
    }

    /// A residue times the element.
    pub fn scale(&self, a: u64) -> Six {
        let mut out = self.0;
        for i in 0..6 {
            out[i] = mul(out[i], a);
        }
        Six(out)
    }

    /// a b.
    pub fn times(&self, b: &Six) -> Six {
        let mut wide = [0u128; 12];
        for i in 0..6 {
            for j in 0..6 {
                wide[i + j] = wide[i + j].wrapping_add((self.0[i] as u128).wrapping_mul(b.0[j] as u128));
            }
        }
        let mut out = Six::default();
        for i in 0..6 {
            out.0[i] = reduce(wide[i].wrapping_add(wide[6 + i].wrapping_mul(TWIST as u128)));
        }
        out
    }

    /// The next element of a stream.
    pub fn draw(s: &mut Stream) -> Six {
        Six([draw(s), draw(s), draw(s), draw(s), draw(s), draw(s)])
    }

    /// Appends the bytes.
    pub fn encode(&self, out: &mut Vec<u8>) {
        crate::wire::put_wide(out, &self.0, 49);
    }

    /// From exactly its bytes.
    pub fn decode(b: &[u8]) -> Result<Six, Abort> {
        Ok(Six::of(&take(b, 6)?))
    }
}

/// Appends residues, or the coefficients of whole elements, six to an element.
pub(crate) fn put_ring(out: &mut Vec<u8>, values: &[u64], whole: bool) {
    if !whole {
        return crate::wire::put_wide(out, values, 49);
    }
    for i in 0..values.len() / 6 {
        crate::wire::put_wide(out, &values[6 * i..6 * (i + 1)], 49);
    }
}

/// count residues, or the coefficients of count whole elements, from exactly their bytes.
pub(crate) fn take_ring(b: &[u8], whole: bool, count: usize) -> Result<Vec<u64>, Abort> {
    if !whole {
        return take(b, count);
    }
    if b.len() != Six::BYTES * count {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(6 * count);
    for i in 0..count {
        out.extend_from_slice(&take(&b[Six::BYTES * i..Six::BYTES * (i + 1)], 6)?);
    }
    Ok(out)
}

/// Whole elements from their coefficients.
pub(crate) fn elements(all: &[u64]) -> Vec<Six> {
    let mut out = Vec::with_capacity(all.len() / 6);
    for i in 0..all.len() / 6 {
        out.push(Six::of(&all[6 * i..]));
    }
    out
}

/// Residues from exactly their bytes, 49 bits each.
pub fn take(b: &[u8], count: usize) -> Result<Vec<u64>, Abort> {
    let (out, mut good) = (crate::wire::take_wide(b, count, 49)?, true);
    for i in 0..count {
        good &= out[i] < P;
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_rules_agree_with_long_division() {
        let mut x = 1u128;
        for i in 0..200_000u128 {
            x = x.wrapping_mul(0x2545_f491_4f6c_dd1d_9e37_79b9_7f4a_7c15).wrapping_add(i) % (1 << 110);
            let near = (x % P as u128) as u64;
            for r in [near, near % 3, P - 1 - near % 3] {
                assert_eq!(down(r) as u128, ((r as u128) << 41) / P as u128);
            }
            assert_eq!(reduce(x), near);
            let r = (i % (1 << 17)) as u64;
            assert_eq!(up(r) as u128, (P as u128 * r as u128 + (1 << 16)) >> 17);
        }
        assert_eq!((reduce((1 << 110) - 1) as u128, mul(inverse(5), 5)), (((1 << 110) - 1) % P as u128, 1));
    }

    #[test]
    fn products_follow_the_schoolbook_rule() {
        let power = |i: usize| Six(core::array::from_fn(|a| (a == i) as u64));
        assert_eq!(power(5).times(&power(1)), Six([7, 0, 0, 0, 0, 0]));
        let (mut s, most) = (crate::hash::oracle("seed-engine/test", &[]), Six([P - 1; 6]));
        for (a, b) in (0..50).map(|_| (Six::draw(&mut s), Six::draw(&mut s))).chain([(most, most)]) {
            let mut want = [0u128; 6];
            for (i, j) in (0..36).map(|k| (k / 6, k % 6)) {
                let term = a.0[i] as u128 * b.0[j] as u128 % P as u128 * if i + j < 6 { 1 } else { 7 };
                want[(i + j) % 6] = (want[(i + j) % 6] + term) % P as u128;
            }
            assert_eq!(a.times(&b).0.map(u128::from), want);
            assert_eq!(a.plus(&b).minus(&b), a);
            assert_eq!(a.scale(b.0[0]), a.times(&Six([b.0[0], 0, 0, 0, 0, 0])));
        }
    }

    #[test]
    fn residues_and_strings_out_of_range_are_refused() {
        let read = |last: u64, fill: u8| {
            let mut bytes = Vec::new();
            Six([0, 1, 2, 3, 4, last]).encode(&mut bytes);
            bytes[Six::BYTES - 1] |= fill;
            Six::decode(&bytes)
        };
        assert_eq!(read(P - 1, 0), Ok(Six([0, 1, 2, 3, 4, P - 1])));
        assert!(
            [read(P, 0), read((1 << 49) - 1, 0), read(0, 64)].iter().all(|x| *x == Err(Abort::Malformed))
        );
        assert!(take(&[0; 7], 1).is_ok() && take(&[0; 6], 1).is_err() && take(&[0; 8], 1).is_err());
        assert!(fits(0) && fits(ROOM - 1) && !fits(ROOM) && !fits(u64::MAX));
        assert_eq!((ROOM % P, (u64::MAX - ROOM) / P), (0, 0));
        let [mut s, mut again] = [0; 2].map(|_| crate::hash::oracle("seed-engine/test", &[]));
        let (mut bytes, mut refused) = (vec![0; 8 << 20], 0);
        again.squeeze(&mut bytes);
        for x in bytes.as_chunks().0.iter().map(|b| u64::from_le_bytes(*b)) {
            if x < ROOM {
                assert_eq!(draw(&mut s), x % P);
            } else {
                refused += 1;
            }
        }
        assert!(refused > 3);
    }

    #[test]
    fn the_twist_is_no_square_and_no_cube() {
        let power =
            |e: u64| (0..49).rev().fold(1, |x, i| mul(mul(x, x), if (e >> i) & 1 == 1 { TWIST } else { 1 }));
        assert!(power((P - 1) / 2) != 1 && power((P - 1) / 3) != 1 && power(P - 1) == 1 && P % 6 == 1);
    }
}
