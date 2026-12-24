//! The field E = GF(2^m) of the points of bits. Public elements are bytes. A vector of secret points has m planes of
//! words: bit c of lane i is bit i mod 64 of word c W + i / 64, for W words to a plane.
use crate::Set;

/// The field for a number of holders.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Small {
    /// The degree m: 2, 4 or 8.
    pub m: usize,
    /// The low terms of the modulus z^m + ..., one bit for each.
    pub low: u8,
}

impl Small {
    /// The least of the three fields with more than n elements.
    pub fn of(n: usize) -> Small {
        if n < 4 {
            Small { m: 2, low: 0b11 }
        } else if n < 16 {
            Small { m: 4, low: 0b11 }
        } else {
            Small { m: 8, low: 0x1b }
        }
    }

    /// z a, for a public a.
    pub fn double(self, a: u8) -> u8 {
        let shifted = ((a as u32) << 1 & ((1 << self.m) - 1)) as u8;
        if (a >> (self.m - 1)) & 1 == 1 { shifted ^ self.low } else { shifted }
    }

    /// a b, for public a and b.
    pub fn mul(self, a: u8, b: u8) -> u8 {
        let (mut out, mut a) = (0, a);
        for c in 0..self.m {
            if (b >> c) & 1 == 1 {
                out ^= a;
            }
            a = self.double(a);
        }
        out
    }

    /// 1 / a for a public a, and 0 for 0.
    pub fn inverse(self, a: u8) -> u8 {
        let (mut out, mut square) = (1, a);
        for _ in 1..self.m {
            square = self.mul(square, square);
            out = self.mul(out, square);
        }
        out
    }

    /// The value at holder j's point of the polynomial with zeros on the set and the value 1 at a, which is no
    /// holder's point.
    pub fn phi_at(self, set: Set, j: usize, a: u8) -> u8 {
        let (mut above, mut below) = (1, 1);
        for u in 0..32 {
            if (set >> u) & 1 == 1 {
                above = self.mul(above, (u as u8 + 1) ^ (j as u8 + 1));
                below = self.mul(below, (u as u8 + 1) ^ a);
            }
        }
        self.mul(above, self.inverse(below))
    }

    /// L_j: the weight of holder j in interpolation at 0 from the points of the panel.
    pub fn lagrange(self, panel: Set, j: usize) -> u8 {
        self.lagrange_at(panel, j, 0)
    }

    /// The same in interpolation at the point a.
    pub fn lagrange_at(self, panel: Set, j: usize, a: u8) -> u8 {
        self.inverse(self.phi_at(panel & !(1 << j), j, a))
    }

    /// Adds a x to out, for vectors of points with w words to a plane and a public a.
    pub fn add_scaled(self, out: &mut [u64], x: &[u64], w: usize, a: u8) {
        let mut column = a;
        for c in 0..self.m {
            for d in 0..self.m {
                if (column >> d) & 1 == 1 {
                    let (into, from) = (&mut out[d * w..(d + 1) * w], &x[c * w..(c + 1) * w]);
                    for i in 0..w {
                        into[i] ^= from[i];
                    }
                }
            }
            column = self.double(column);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn weights_interpolate_at_zero() {
        assert_eq!(
            (Small::of(16).mul(0x57, 0x83), Small::of(15).mul(8, 2), Small::of(3).mul(2, 2)),
            (0xc1, 3, 3)
        );
        for (n, panel) in [(3, 0b111), (15, 0b100_0000_1010_0110), (31, 0x4001_8421u32)] {
            let (e, members) = (Small::of(n), crate::program::members(panel));
            let at_zero = |p: &dyn Fn(u8) -> u8| {
                members.iter().fold(0, |s, &j| s ^ e.mul(e.lagrange(panel, j), p(j as u8 + 1)))
            };
            assert_eq!((at_zero(&|_| 1), at_zero(&|x| 3 ^ e.mul(x, x))), (1, 3));
            assert!(
                members.iter().all(|&j| e.phi_at(panel, j, 0) == 0 && e.phi_at(panel & !(1 << j), j, 0) != 0)
            );
        }
    }
}
