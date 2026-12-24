//! The field F = K[Z] / (Z^32 + Z^3 + z Z + z^2) of 2^256 elements. An element has eight planes: bit a of plane c is
//! the coefficient of z^c Z^a. Its 32 bytes are the planes in order, each low end first. A product takes Karatsuba's
//! three products at each of three halvings in z, and 27 carry-less products of planes, made of integer products of
//! parts with holes. No branch or index depends on an element.
use super::small;
use zeroize::Zeroize;

/// An element.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(test, feature = "dealer"), derive(Debug))]
pub struct Ext(pub [u32; 8]);

impl Zeroize for Ext {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

/// The products of planes that one product takes.
pub const LEAVES: usize = 27;
/// Every fourth bit. A product of two parts has at most eight terms at a place, so no carry reaches the next place.
pub const HOLES: u64 = 0x1111_1111_1111_1111;

/// The planes that leaf number l adds up, one bit for each plane.
pub const fn leaf(l: usize) -> u8 {
    let (high, middle, low) = ([0x0f, 0xf0, 0xff], [0x33, 0xcc, 0xff], [0x55, 0xaa, 0xff]);
    high[l / 9] & middle[l / 3 % 3] & low[l % 3]
}

/// The left or right factors of the leaves.
pub fn expand(x: &Ext) -> [u32; LEAVES] {
    let mut out = [0u32; LEAVES];
    for l in 0..LEAVES {
        for c in 0..8 {
            if (leaf(l) >> c) & 1 == 1 {
                out[l] ^= x.0[c];
            }
        }
    }
    out
}

/// The carry-less product of two planes.
fn clmul(x: u32, y: u32) -> u64 {
    let mut out = 0;
    for r in 0..4 {
        let mut sum = 0u64;
        for i in 0..4 {
            let (a, b) = (x as u64 & (HOLES << i), y as u64 & (HOLES << ((r + 4 - i) % 4)));
            sum ^= a.wrapping_mul(b);
        }
        out |= sum & (HOLES << r);
    }
    out
}

/// low + z^h (middle + low + high) + z^(2h) high, for three polynomials of 2h - 1 terms from place at on.
#[inline(always)]
fn join<const N: usize>(p: &[[u64; N]], at: usize, h: usize, out: &mut [[u64; N]], to: usize) {
    let n = 2 * h - 1;
    for i in 0..n {
        for k in 0..N {
            let (low, high, middle) = (p[at + i][k], p[at + n + i][k], p[at + 2 * n + i][k]);
            out[to + i][k] ^= low;
            out[to + h + i][k] ^= middle ^ low ^ high;
            out[to + 2 * h + i][k] ^= high;
        }
    }
}

/// Takes the terms from z^8 on down, by z^8 = z^4 + z^3 + z + 1.
#[inline(always)]
pub fn lower<const N: usize>(p: &mut [[u64; N]; 15]) {
    for c in (8..15).rev() {
        for k in 0..N {
            p[c - 8][k] ^= p[c][k];
            p[c - 7][k] ^= p[c][k];
            p[c - 5][k] ^= p[c][k];
            p[c - 4][k] ^= p[c][k];
        }
    }
}

/// The planes of the N elements that products of leaves, or sums of such products, stand for.
pub fn gather<const N: usize>(p: &[[u64; N]; LEAVES]) -> [[u32; N]; 8] {
    let (mut three, mut seven, mut all) = ([[0u64; N]; 27], [[0u64; N]; 21], [[0u64; N]; 15]);
    for g in 0..9 {
        join(p, 3 * g, 1, &mut three, 3 * g);
    }
    for g in 0..3 {
        join(&three, 9 * g, 2, &mut seven, 7 * g);
    }
    join(&seven, 0, 4, &mut all, 0);
    lower(&mut all);
    // Z^32 = Z^3 + z Z + z^2, twice, since the first pass reaches Z^33. Planes 8 and 9 take what z and z^2 lift.
    for _ in 0..2 {
        let mut next = [[0u64; N]; 15];
        for c in 0..8 {
            for k in 0..N {
                let high = all[c][k] >> 32;
                next[c][k] ^= (all[c][k] & 0xffff_ffff) ^ (high << 3);
                next[c + 1][k] ^= high << 1;
                next[c + 2][k] ^= high;
            }
        }
        lower(&mut next);
        all = next;
    }
    let mut out = [[0u32; N]; 8];
    for c in 0..8 {
        for k in 0..N {
            out[c][k] = all[c][k] as u32;
        }
    }
    out
}

impl Ext {
    /// Zero.
    pub const ZERO: Ext = Ext([0; 8]);

    /// An element of K.
    pub fn small(a: u8) -> Ext {
        let mut out = [0; 8];
        for c in 0..8 {
            out[c] = (a >> c) as u32 & 1;
        }
        Ext(out)
    }

    /// The element of 32 bytes.
    pub fn decode(b: &[u8]) -> Ext {
        let mut out = [0; 8];
        for i in 0..32 {
            out[i / 4] |= (b[i] as u32) << (8 * (i % 4));
        }
        Ext(out)
    }

    /// The element of four words, which hold its bytes in order.
    pub fn of_words(w: &[u64]) -> Ext {
        let mut out = [0; 8];
        for c in 0..8 {
            out[c] = (w[c / 2] >> (32 * (c % 2))) as u32;
        }
        Ext(out)
    }

    /// Appends the 32 bytes.
    pub fn encode(&self, out: &mut Vec<u8>) {
        for c in 0..8 {
            out.extend_from_slice(&self.0[c].to_le_bytes());
        }
    }

    /// The sum.
    pub fn plus(&self, b: &Ext) -> Ext {
        let mut out = self.0;
        for c in 0..8 {
            out[c] ^= b.0[c];
        }
        Ext(out)
    }

    /// z times the element.
    pub fn double(&self) -> Ext {
        let p = &self.0;
        Ext([p[7], p[0] ^ p[7], p[1], p[2] ^ p[7], p[3] ^ p[7], p[4], p[5], p[6]])
    }

    /// The product with a public element of K.
    pub fn scale(&self, a: u8) -> Ext {
        let (mut out, mut x) = (Ext::ZERO, *self);
        for c in 0..8 {
            if (a >> c) & 1 == 1 {
                out = out.plus(&x);
            }
            x = x.double();
        }
        out
    }

    /// The product.
    pub fn times(&self, b: &Ext) -> Ext {
        let (x, y) = (expand(self), expand(b));
        let mut p = [[0u64; 1]; LEAVES];
        for l in 0..LEAVES {
            p[l][0] = clmul(x[l], y[l]);
        }
        Ext::of_planes(&gather(&p))
    }

    /// The element of eight planes of one element.
    pub fn of_planes(p: &[[u32; 1]; 8]) -> Ext {
        Ext([p[0][0], p[1][0], p[2][0], p[3][0], p[4][0], p[5][0], p[6][0], p[7][0]])
    }

    /// Whether a public element is one of the nodes 0 to 14.
    pub fn is_node(&self) -> bool {
        let mut found = false;
        for i in 0..15 {
            found |= *self == Ext::small(i);
        }
        found
    }
}

/// The weights of the nodes 0 to n - 1 at a public element.
pub fn basis(n: usize, at: &Ext) -> Vec<Ext> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let mut w = Ext::small(1);
        for m in 0..n {
            if m != i {
                w = w.times(&at.plus(&Ext::small(m as u8))).scale(small::inverse((i ^ m) as u8));
            }
        }
        out.push(w);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Coefficient by coefficient, as polynomials over K.
    fn plain(a: &Ext, b: &Ext) -> Ext {
        let at = |x: &Ext, i: usize| (0..8).fold(0u8, |s, c| s | ((x.0[c] >> i) as u8 & 1) << c);
        let mut p = [0u8; 63];
        for i in 0..32 {
            for j in 0..32 {
                p[i + j] ^= small::mul(at(a, i), at(b, j));
            }
        }
        for k in (32..63).rev() {
            p[k - 29] ^= p[k];
            p[k - 31] ^= small::mul(2, p[k]);
            p[k - 32] ^= small::mul(4, p[k]);
        }
        Ext(core::array::from_fn(|c| (0..32).fold(0, |s, i| s | ((p[i] >> c) as u32 & 1) << i)))
    }

    #[test]
    fn products_match_the_plain_rule() {
        let mut d = glaze::draw::Draw::new("pingo/test", &[b"ext"]);
        let mut all = vec![Ext::ZERO, Ext::small(1), Ext([u32::MAX; 8])];
        all.extend((0..12).map(|_| Ext::decode(&d.key())));
        for a in &all {
            for b in &all {
                assert_eq!(a.times(b), plain(a, b));
            }
            assert_eq!(a.scale(0xb7), a.times(&Ext::small(0xb7)));
        }
    }

    /// Z^(256^32) = Z, and Z^(256^16) + Z has order dividing 2^256 - 1, so it is a unit and no factor has degree 16 or a
    /// divisor of it.
    #[test]
    fn the_modulus_is_irreducible() {
        let squares = |x: Ext, n: usize| (0..n).fold(x, |y, _| y.times(&y));
        let z = Ext([2, 0, 0, 0, 0, 0, 0, 0]);
        let half = squares(z, 128);
        assert!(half != z && squares(half, 128) == z);
        let unit = half.plus(&z);
        assert_eq!((1..256).fold(unit, |y, _| y.times(&y).times(&unit)), Ext::small(1));
    }

    #[test]
    fn weights_interpolate() {
        let at = Ext([9, 8, 7, 6, 5, 4, 3, 2]);
        let sum = basis(15, &at).iter().enumerate().fold(Ext::ZERO, |s, (i, w)| s.plus(&w.scale(i as u8)));
        assert_eq!(sum, at);
        assert!(Ext::small(14).is_node() && !Ext::small(15).is_node() && !at.is_node());
    }

    #[test]
    fn the_nodes_are_zero_to_fourteen() {
        assert!((0..=255).all(|a| Ext::small(a).is_node() == (a < 15)));
        let mut other = Ext::small(1);
        other.0[0] |= 2;
        assert!(!other.is_node());
    }
}
