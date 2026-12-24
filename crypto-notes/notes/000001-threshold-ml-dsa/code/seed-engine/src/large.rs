//! Residues modulo the larger of the two primes of 49 bits, P = 60,392,640 q + 1, and the field of P^6 elements.
use crate::Abort;
use crate::Set;
use mldsa::keccak::Stream;
use zeroize::DefaultIsZeroes;

/// P.
pub const P: u64 = 60_392_640 * 8380417 + 1;
/// 2^112 / P, rounded down.
const OVER: u128 = (1 << 112) / P as u128;
/// The greatest multiple of P up to 2^64. Strings from it on are refused.
pub const ROOM: u64 = (u64::MAX / P) * P;
/// X^6 equals this residue, which is no square and no cube.
const TWIST: u64 = 31;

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

/// 1 / a for a public a.
pub fn inverse(a: u64) -> u64 {
    power(a, P - 2)
}

/// x mod P for any x.
#[inline(always)]
pub fn reduce_long(x: u128) -> u64 {
    reduce((reduce(x >> 60) as u128) << 60 | (x & ((1 << 60) - 1)))
}

/// a^e for a public e under 2^49.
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

/// The next residue of a stream: the first string of eight bytes under ROOM, modulo P. Time shows how many were refused.
pub fn draw(s: &mut Stream) -> u64 {
    let (mut bytes, mut good) = ([0u8; 8], false);
    while !good {
        s.squeeze(&mut bytes);
        good = ct::open(u64::from_le_bytes(bytes) < ROOM);
    }
    reduce(u64::from_le_bytes(bytes) as u128)
}

/// An element of the field of P^6 elements, modulo X^6 - TWIST.
#[derive(Clone, Copy, Default)]
#[cfg_attr(any(test, feature = "lab"), derive(Debug, PartialEq, Eq))]
pub struct Six(pub [u64; 6]);

impl DefaultIsZeroes for Six {}

impl Six {
    /// Bytes of an element: six values of 49 bits.
    pub const BYTES: usize = 37;

    /// From six residues.
    pub fn of(v: &[u64]) -> Six {
        Six([v[0], v[1], v[2], v[3], v[4], v[5]])
    }

    /// A residue as an element.
    pub fn embed(a: u64) -> Six {
        Six([a, 0, 0, 0, 0, 0])
    }

    /// a + b.
    pub fn plus(&self, b: &Six) -> Six {
        let mut out = [0; 6];
        for i in 0..6 {
            out[i] = add(self.0[i], b.0[i]);
        }
        Six(out)
    }

    /// a - b.
    pub fn minus(&self, b: &Six) -> Six {
        let mut out = [0; 6];
        for i in 0..6 {
            out[i] = sub(self.0[i], b.0[i]);
        }
        Six(out)
    }

    /// A residue times the element.
    pub fn scale(&self, a: u64) -> Six {
        let mut out = [0; 6];
        for i in 0..6 {
            out[i] = mul(self.0[i], a);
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

/// Elements from their coefficients.
pub fn elements(v: &[u64]) -> Vec<Six> {
    let mut out = Vec::with_capacity(v.len() / 6);
    for i in 0..v.len() / 6 {
        out.push(Six::of(&v[6 * i..]));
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
            assert_eq!(reduce(x), near);
            assert_eq!(reduce_long(x << 18) as u128, (x << 18) % P as u128);
        }
        assert_eq!((reduce((1 << 110) - 1) as u128, mul(inverse(5), 5)), (((1 << 110) - 1) % P as u128, 1));
    }

    #[test]
    fn the_twist_is_no_square_and_no_cube() {
        let power =
            |e: u64| (0..49).rev().fold(1, |x, i| mul(mul(x, x), if (e >> i) & 1 == 1 { TWIST } else { 1 }));
        assert!(power((P - 1) / 2) != 1 && power((P - 1) / 3) != 1 && power(P - 1) == 1 && P % 6 == 1);
    }
}
