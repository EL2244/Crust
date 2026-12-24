//! The check ring of bits, K = GF(2)[x] / (x^256 + x^10 + x^5 + x^2 + 1). Bit i of the four words is the coefficient of
//! x^i, and x generates the group of units. No call branches on or indexes by an element unless it says public.
use crate::small::Small;
use mldsa::keccak::Stream;

/// An element.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(align(32))]
pub struct K(pub [u64; 4]);

/// A sum of products before its reduction.
#[derive(Clone, Copy, Default)]
pub struct Wide(pub [u64; 8]);

impl zeroize::DefaultIsZeroes for K {}
impl zeroize::DefaultIsZeroes for Wide {}

impl AsRef<[u64; 4]> for K {
    #[inline(always)]
    fn as_ref(&self) -> &[u64; 4] {
        &self.0
    }
}

impl AsMut<[u64; 4]> for K {
    #[inline(always)]
    fn as_mut(&mut self) -> &mut [u64; 4] {
        &mut self.0
    }
}

/// out[i] = a[i] b[i], for lists of one length.
pub fn times_into(out: &mut [K], a: &[K], b: &[K]) {
    clmul::times_into(out, a, b);
}

/// out[i] = out[i] b[i].
pub fn times_each(out: &mut [K], b: &[K]) {
    clmul::times_each(out, b);
}

/// out[i] = a[i]^2.
pub fn square_into(out: &mut [K], a: &[K]) {
    clmul::square_into(out, a);
}

/// out[i] = out[i] + s d[i].
pub fn scale_add(out: &mut [K], d: &[K], s: &K) {
    clmul::scale_add(out, d, &s.0);
}

/// The images of z for m = 2, 4 and 8.
const ROOTS: [K; 3] = [
    K([0x100010134, 1, 1, 0]),
    K([0xbcf4ec0984fdbe02, 0xe51e79c403b84432, 0xf0da07817b38a3bb, 0xf124d64b72c61db7]),
    K([0x62f5e91034e673d6, 0x903921551988a7c4, 0xdadd7f3733a60384, 0xa7e6999d3db0958f]),
];

impl Wide {
    /// Adds a b.
    #[inline(always)]
    pub fn add_product(&mut self, a: &K, b: &K) {
        let p = clmul::product(&a.0, &b.0);
        for i in 0..8 {
            self.0[i] ^= p[i];
        }
    }

    /// Adds the inner product of two vectors of one length.
    #[inline(always)]
    pub fn add_dot(&mut self, a: &[K], b: &[K]) {
        let p = clmul::dot(a, b);
        for i in 0..8 {
            self.0[i] ^= p[i];
        }
    }

    /// The element.
    #[inline(always)]
    pub fn reduce(&self) -> K {
        K(clmul::reduce(&self.0))
    }
}

impl K {
    /// Zero.
    pub const ZERO: K = K([0; 4]);
    /// One.
    pub const ONE: K = K([1, 0, 0, 0]);
    /// x, which generates the group of units.
    pub const GENERATOR: K = K([2, 0, 0, 0]);

    /// The sum.
    #[inline(always)]
    pub fn plus(&self, b: &K) -> K {
        K([self.0[0] ^ b.0[0], self.0[1] ^ b.0[1], self.0[2] ^ b.0[2], self.0[3] ^ b.0[3]])
    }

    /// The product.
    #[inline(always)]
    pub fn times(&self, b: &K) -> K {
        K(clmul::times(&self.0, &b.0))
    }

    /// The square.
    #[inline(always)]
    pub fn square(&self) -> K {
        K(clmul::square(&self.0))
    }

    /// The inner product of two vectors of one length.
    #[inline(always)]
    pub fn dot(a: &[K], b: &[K]) -> K {
        K(clmul::inner(a, b))
    }

    /// The product with x^a, for a public a under 256.
    #[cfg(test)]
    pub fn shifted(&self, a: usize) -> K {
        let (x, s) = (&self.0, a % 64);
        let carry = [(x[0] >> 1) >> (63 - s), (x[1] >> 1) >> (63 - s), (x[2] >> 1) >> (63 - s)];
        let y = [x[0] << s, x[1] << s | carry[0], x[2] << s | carry[1], x[3] << s | carry[2]];
        let top = (x[3] >> 1) >> (63 - s);
        match a / 64 {
            0 => Wide([y[0], y[1], y[2], y[3], top, 0, 0, 0]).reduce(),
            1 => Wide([0, y[0], y[1], y[2], y[3], top, 0, 0]).reduce(),
            2 => Wide([0, 0, y[0], y[1], y[2], y[3], top, 0]).reduce(),
            _ => Wide([0, 0, 0, y[0], y[1], y[2], y[3], top]).reduce(),
        }
    }

    /// The power with a public exponent of four words, low word first.
    pub fn power(&self, e: &[u64; 4]) -> K {
        let mut out = K::ONE;
        for i in 0..256 {
            out = out.square();
            if (e[3 - i / 64] >> (63 - i % 64)) & 1 == 1 {
                out = out.times(self);
            }
        }
        out
    }

    /// self^(2^n).
    fn squares(&self, n: usize) -> K {
        let mut out = *self;
        for _ in 0..n {
            out = out.square();
        }
        out
    }

    /// The inverse, and 0 for 0: the square of self^(2^255 - 1), with 255 = 2 (2 (... 2 + 1 ...) + 1) + 1.
    pub fn inverse(&self) -> K {
        let (mut out, mut n) = (*self, 1);
        for _ in 0..7 {
            out = out.squares(n).times(&out).square().times(self);
            n = 2 * n + 1;
        }
        out.square()
    }

    /// The element of the first 32 bytes, low end first.
    pub fn decode(b: &[u8]) -> K {
        let mut out = [0; 4];
        for i in 0..4 {
            let mut word = [0u8; 8];
            word.copy_from_slice(&b[8 * i..8 * i + 8]);
            out[i] = u64::from_le_bytes(word);
        }
        K(out)
    }

    /// Appends the 32 bytes.
    pub fn encode(&self, out: &mut Vec<u8>) {
        for i in 0..4 {
            out.extend_from_slice(&self.0[i].to_le_bytes());
        }
    }

    /// The element of the next 32 bytes.
    pub fn draw(s: &mut Stream) -> K {
        let mut b = [0u8; 32];
        s.squeeze(&mut b);
        K::decode(&b)
    }

    /// The node with the digits of m.
    pub fn node(m: usize) -> K {
        K([m as u64, 0, 0, 0])
    }

    /// Whether a public element is one of the nodes 0 to 14.
    pub fn is_node(&self) -> bool {
        self.0[0] < 15 && self.0[1] | self.0[2] | self.0[3] == 0
    }

    /// The images of 1, z, ..., z^(m - 1), and zeros after them.
    pub fn powers(e: Small) -> [K; 8] {
        let (mut out, z) = ([K::ZERO; 8], ROOTS[e.m.trailing_zeros() as usize - 1]);
        out[0] = K::ONE;
        for c in 1..e.m {
            out[c] = out[c - 1].times(&z);
        }
        out
    }

    /// The image of a public element of E.
    pub fn embed(e: Small, a: u8) -> K {
        let (mut out, z) = (K::ZERO, K::powers(e));
        for c in 0..e.m {
            if (a >> c) & 1 == 1 {
                out = out.plus(&z[c]);
            }
        }
        out
    }

    /// The weights of the nodes 0 to n - 1 at a public element.
    pub fn basis(n: usize, at: &K) -> Vec<K> {
        let (mut out, mut below, mut before) = (vec![K::ONE; n], vec![K::ONE; n], vec![K::ONE; n + 1]);
        for i in 0..n {
            for m in 0..n {
                if m != i {
                    out[i] = out[i].times(&at.plus(&K::node(m)));
                    below[i] = below[i].times(&K::node(i ^ m));
                }
            }
            before[i + 1] = before[i].times(&below[i]);
        }
        // One inversion serves all denominators.
        let mut rest = before[n].inverse();
        for j in 0..n {
            let i = n - 1 - j;
            out[i] = out[i].times(&rest.times(&before[i]));
            rest = rest.times(&below[i]);
        }
        out
    }
}

/// The point of the whole value sum_a x^a b_a, for the 256 bits b_a whose points stand in the four words from at on in
/// each of the m planes of a vector with w words to a plane. Words past w count as zero. z is K::powers.
pub fn pack(z: &[K; 8], m: usize, planes: &[u64], w: usize, at: usize) -> K {
    let mut parts = [K::ZERO; 8];
    for c in 0..m {
        for i in 0..4 {
            if at + i < w {
                parts[c].0[i] = planes[c * w + at + i];
            }
        }
    }
    K::dot(&z[..m], &parts[..m])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The primes of 2^256 - 1, which is the product of the first eight Fermat numbers.
    const PRIMES: [u128; 11] = [
        3,
        5,
        17,
        257,
        641,
        65537,
        274177,
        6700417,
        67280421310721,
        59649589127497217,
        5704689200685129054721,
    ];

    /// The product of the primes but one, in four words.
    fn cofactor(without: usize) -> [u64; 4] {
        let mut out = [1u32, 0, 0, 0, 0, 0, 0, 0];
        for p in (0..11).filter(|i| *i != without).map(|i| PRIMES[i]) {
            let mut carry = 0u128;
            for limb in &mut out {
                carry += *limb as u128 * p;
                (*limb, carry) = (carry as u32, carry >> 32);
            }
            assert_eq!(carry, 0);
        }
        core::array::from_fn(|i| out[2 * i] as u64 | (out[2 * i + 1] as u64) << 32)
    }

    /// An element of order 2^256 - 1 shows that all nonzero elements are units, so the modulus is irreducible.
    #[test]
    fn x_generates_the_units() {
        let x = K::GENERATOR;
        assert_eq!((cofactor(11), x.power(&[u64::MAX; 4])), ([u64::MAX; 4], K::ONE));
        assert!((0..11).all(|i| x.power(&cofactor(i)) != K::ONE));
        assert_eq!(x.times(&x).times(&x).power(&cofactor(0)), K::ONE);
    }

    #[test]
    fn each_small_field_lies_in_k() {
        for (n, i) in [(3, 1), (15, 1), (16, 5)] {
            let e = Small::of(n);
            for a in (0..1usize << e.m).map(|a| a as u8) {
                for b in (0..1usize << e.m).step_by(e.m - 1).map(|b| b as u8) {
                    assert_eq!(K::embed(e, a).times(&K::embed(e, b)), K::embed(e, e.mul(a, b)));
                }
                assert!(a == 0 || e.mul(a, e.inverse(a)) == 1);
            }
            let step = u64::MAX / ((1 << e.m) - 1);
            assert_eq!(K::node(2).power(&[step; 4]).power(&[i, 0, 0, 0]), K::embed(e, 2));
        }
    }

    #[test]
    fn inverses_shifts_and_weights() {
        let mut s = crate::hash::oracle("seed-engine/test", &[]);
        let a = K::draw(&mut s);
        assert_eq!((a.times(&a.inverse()), K::ZERO.inverse()), (K::ONE, K::ZERO));
        assert!((0..256).all(|i| a.shifted(i) == a.times(&K::node(2).power(&[i as u64, 0, 0, 0]))));
        for n in [2, 8, 15] {
            let nodes: Vec<K> = (0..n).map(K::node).collect();
            assert_eq!(K::dot(&K::basis(n, &a), &nodes), a);
            assert_eq!(K::basis(n, &K::node(1))[..2], [K::ZERO, K::ONE]);
        }
        assert!(K::node(14).is_node() && !K::node(15).is_node() && !a.is_node());
    }
}
