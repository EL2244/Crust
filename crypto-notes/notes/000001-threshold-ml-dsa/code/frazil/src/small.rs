//! Residues modulo M_0, its primes and p', and vectors for one prime in 33 bytes.
use mldsa::Stream;
use seed_engine::Set;
use zeroize::Zeroize;

/// Bytes of a vector for one prime.
pub const PACKED: usize = 33;

/// A modulus from 2 to 2^31.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Modulus {
    /// Its value.
    pub m: u64,
    over: u64,
}

impl Modulus {
    /// For this value.
    pub fn new(m: u64) -> Modulus {
        Modulus { m, over: u64::MAX / m }
    }

    /// x mod m. The guess of the quotient is at most one too low.
    #[inline(always)]
    pub fn reduce(&self, x: u64) -> u64 {
        let guess = ((x as u128).wrapping_mul(self.over as u128) >> 64) as u64;
        let y = x.wrapping_sub(guess.wrapping_mul(self.m)).wrapping_sub(self.m);
        y.wrapping_add(self.m & (y >> 63).wrapping_neg())
    }

    /// a + b.
    #[inline(always)]
    pub fn add(&self, a: u64, b: u64) -> u64 {
        self.reduce(a.wrapping_add(b))
    }

    /// a - b.
    #[inline(always)]
    pub fn sub(&self, a: u64, b: u64) -> u64 {
        self.reduce(a.wrapping_add(self.m).wrapping_sub(b))
    }

    /// a b.
    #[inline(always)]
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        self.reduce(a.wrapping_mul(b))
    }

    /// 1 / a for a public unit a.
    pub fn inverse(&self, a: u64) -> u64 {
        let (mut r, mut next, mut s, mut t) = (self.m, a % self.m, 0, 1);
        while next != 0 {
            let k = r / next;
            (r, next, s, t) = (next, r % next, t, self.sub(s, self.mul(k, t)));
        }
        s
    }

    /// phi_U(j), where each prime factor of m exceeds the number of holders.
    pub fn phi(&self, set: Set, j: usize) -> u64 {
        let (mut over, mut under) = (1, 1);
        for u in 0..32 {
            if (set >> u) & 1 == 1 {
                over = self.mul(over, self.sub(u + 1, j as u64 + 1));
                under = self.mul(under, u + 1);
            }
        }
        self.mul(over, self.inverse(under))
    }

    /// The weight of holder j in interpolation at 0 from the points of the panel.
    pub fn lagrange(&self, panel: Set, j: usize) -> u64 {
        self.inverse(self.phi(panel & !(1 << j), j))
    }

    /// Fills out from strings of four bytes, or of two if m is under 256. A string from the greatest multiple of m on
    /// is refused, and time shows how many were.
    pub fn draw(&self, s: &mut Stream, out: &mut [u64]) {
        let size = if self.m < 256 { 2 } else { 4 };
        let (room, mut bytes, mut at) = ((1 << (8 * size)) / self.m * self.m, [0u8; 4], 0);
        while at < out.len() {
            s.squeeze(&mut bytes[..size]);
            let x = u32::from_le_bytes(bytes) as u64;
            out[at] = self.reduce(x);
            at += ct::open(x.wrapping_sub(room) >> 63) as usize;
        }
        bytes.zeroize();
    }

    /// The values of a vector for this prime, the least count with m^count >= 2^256.
    pub fn count(&self) -> usize {
        let (mut limbs, mut out) = ([0; 9], 0);
        limbs[0] = 1;
        while limbs[8] == 0 {
            times(&mut limbs, self.m, 0);
            out += 1;
        }
        out
    }

    /// The number with these digits in base m, lowest first.
    pub fn pack(&self, values: &[u64]) -> [u8; PACKED] {
        let (mut limbs, mut out) = ([0; 9], [0; PACKED]);
        for i in 0..values.len() {
            times(&mut limbs, self.m, values[values.len() - 1 - i]);
        }
        for i in 0..PACKED {
            out[i] = (limbs[i / 4] >> (8 * (i % 4))) as u8;
        }
        limbs.zeroize();
        out
    }

    /// The count digits of a public number, or None if it has more.
    pub fn unpack(&self, b: &[u8], count: usize) -> Option<Vec<u64>> {
        let (mut limbs, mut out, mut left) = ([0u64; 9], Vec::with_capacity(count), 0);
        for i in 0..PACKED {
            limbs[i / 4] |= (b[i] as u64) << (8 * (i % 4));
        }
        for _ in 0..count {
            out.push(divide(&mut limbs, self.m));
        }
        for k in 0..9 {
            left |= limbs[k];
        }
        if left == 0 { Some(out) } else { None }
    }
}

/// Divides a public x by m, and gives the rest.
fn divide(x: &mut [u64; 9], m: u64) -> u64 {
    let mut rest = 0;
    for k in 0..9 {
        let y = rest << 32 | x[8 - k];
        (x[8 - k], rest) = (y / m, y % m);
    }
    rest
}

/// x m + a, on limbs of 32 bits.
fn times(x: &mut [u64; 9], m: u64, a: u64) {
    let mut carry = a;
    for k in 0..9 {
        let y = x[k].wrapping_mul(m).wrapping_add(carry);
        (x[k], carry) = (y & 0xffff_ffff, y >> 32);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use seed_engine::hash;

    #[test]
    fn vectors_fit_33_bytes_and_come_back() {
        let all =
            [(31, 52), (37, 50), (41, 48), (43, 48), (47, 47), (53, 45), (59, 44), (101, 39), (151, 36)];
        for (p, count) in all {
            let (m, mut v) = (Modulus::new(p), vec![0; count]);
            m.draw(&mut hash::oracle("frazil/test", &[]), &mut v);
            assert!(m.count() == count && m.unpack(&m.pack(&v), count) == Some(v));
            let mut top = m.pack(&vec![p - 1; count]);
            assert_eq!(m.unpack(&top, count), Some(vec![p - 1; count]));
            let low = top.iter().position(|b| *b != 255).unwrap();
            top[..low].fill(0);
            top[low] += 1;
            assert_eq!(m.unpack(&top, count), None);
        }
    }

    #[test]
    fn the_rules_agree_with_long_division() {
        for m in [31, 151, 95_041_567, 259_106_347] {
            let (f, mut x) = (Modulus::new(m), 1u64);
            for i in 0..100_000 {
                x = x.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(i);
                for y in [x, x >> 30, u64::MAX - i, x / m * m, (x / m * m).wrapping_sub(1)] {
                    assert_eq!(f.reduce(y), y % m);
                }
            }
            let sum = |p: &dyn Fn(u64) -> u64| {
                [0, 3, 24].iter().fold(0, |s, &j| f.add(s, f.mul(f.lagrange(0x100_0009, j), p(j as u64 + 1))))
            };
            assert_eq!((sum(&|_| 1), sum(&|x| f.reduce(7 + 5 * x + x * x))), (1, 7));
        }
    }

    #[test]
    fn draws_refuse_the_top_strings() {
        let (m, mut v, mut counts) = (Modulus::new(151), vec![0; 151 * 4000], [0i64; 151]);
        m.draw(&mut hash::oracle("frazil/test", &[]), &mut v);
        v.iter().for_each(|x| counts[*x as usize] += 1);
        assert!(counts.iter().map(|c| (c - 4000).pow(2)).sum::<i64>() < 4000 * 230);
        let (big, mut s, mut w) =
            (Modulus::new(259_106_347), hash::oracle("frazil/test", &[]), vec![0; 1000]);
        big.draw(&mut hash::oracle("frazil/test", &[]), &mut w);
        let mut next = || {
            let mut b = [0; 4];
            s.squeeze(&mut b);
            u32::from_le_bytes(b) as u64
        };
        let kept: Vec<u64> =
            (0..1100).map(|_| next()).filter(|x| *x < 16 * big.m).map(|x| x % big.m).collect();
        assert!(kept.len() < 1100 && kept[..1000] == w);
    }
}
