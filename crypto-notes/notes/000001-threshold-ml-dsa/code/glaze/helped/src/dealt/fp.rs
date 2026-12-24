//! The prime field of p = 2^80 - 93 and its extension K by a root of X^3 - 3. No step branches on a value, but for the
//! skip of a word of a stream that is not below p, and for == and decode, which serve public values.
use core::hint::black_box;
use core::ops::Add;
use core::ops::Mul;
use core::ops::Neg;
use core::ops::Sub;
use mldsa::keccak::Stream;
use zeroize::DefaultIsZeroes;

/// p.
pub const P: u128 = (1 << 80) - 93;
/// Bytes of a residue.
pub const BYTES: usize = 10;
/// Bytes of an element of K.
pub const EXT_BYTES: usize = 30;
const LOW: u128 = (1 << 80) - 1;

/// A residue below p.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(test, feature = "dealer"), derive(Debug))]
pub struct Fp(u128);

impl DefaultIsZeroes for Fp {}

/// x, plus p if its top bit is set.
fn raise(x: u128) -> u128 {
    let mask = black_box(((x >> 64) as i64 >> 63) as u64);
    x.wrapping_add((((mask & 0xffff) as u128) << 64) | (mask & P as u64) as u128)
}

/// The residue of any x below 2^127.
fn fold(x: u128) -> u128 {
    let once = (x & LOW).wrapping_add((x >> 80).wrapping_mul(93));
    let twice = (once & LOW).wrapping_add((once >> 80).wrapping_mul(93));
    raise(twice.wrapping_sub(P))
}

impl Fp {
    /// Zero.
    pub const ZERO: Fp = Fp(0);
    /// One.
    pub const ONE: Fp = Fp(1);

    /// A number below 2^64.
    pub const fn small(x: u64) -> Fp {
        Fp(x as u128)
    }

    /// An integer below 2^120 in size.
    pub fn signed(x: i128) -> Fp {
        Fp(fold((x as u128).wrapping_add(P << 41)))
    }

    /// The representative from 0 to p - 1.
    pub fn value(self) -> u128 {
        self.0
    }

    /// The representative of least size.
    #[cfg(any(test, feature = "dealer"))]
    pub fn centred(self) -> i128 {
        (raise((P / 2).wrapping_sub(self.0)) as i128).wrapping_neg().wrapping_add((P / 2) as i128)
    }

    /// The ten bytes.
    pub fn encode(self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0.to_le_bytes()[..BYTES]);
    }

    /// From ten bytes that have been sent, unless the number is p or more.
    pub fn decode(b: &[u8; BYTES]) -> Option<Fp> {
        let mut w = [0u8; 16];
        w[..BYTES].copy_from_slice(b);
        let x = u128::from_le_bytes(w);
        if x < P { Some(Fp(x)) } else { None }
    }

    /// From a word of 80 bits of a stream, with the verdict whether it lies below p. The verdict is opened.
    pub fn of_word(x: u128) -> Option<Fp> {
        let x = x & LOW;
        if ct::open(black_box(x.wrapping_sub(P) >> 127) == 1) { Some(Fp(x)) } else { None }
    }

    /// The next word of 80 bits of a stream that lies below p.
    pub fn draw(s: &mut Stream) -> Fp {
        loop {
            let mut w = [0u8; 16];
            s.squeeze(&mut w[..BYTES]);
            if let Some(x) = Fp::of_word(u128::from_le_bytes(w)) {
                return x;
            }
        }
    }

    /// The inverse, and zero for zero.
    pub fn inverse(self) -> Fp {
        let mut out = Fp::ONE;
        for bit in (0..80).rev() {
            out = out * out;
            if ((P - 2) >> bit) & 1 == 1 {
                out = out * self;
            }
        }
        out
    }
}

impl Add for Fp {
    type Output = Fp;
    fn add(self, b: Fp) -> Fp {
        Fp(raise(self.0.wrapping_add(b.0).wrapping_sub(P)))
    }
}

impl Sub for Fp {
    type Output = Fp;
    fn sub(self, b: Fp) -> Fp {
        Fp(raise(self.0.wrapping_sub(b.0)))
    }
}

impl Neg for Fp {
    type Output = Fp;
    fn neg(self) -> Fp {
        Fp::ZERO - self
    }
}

/// A sum of at most 2^38 residues and products, before its reduction.
#[derive(Clone, Copy, Default)]
pub struct Loose(u128);

impl DefaultIsZeroes for Loose {}

impl Loose {
    /// A residue.
    pub fn of(x: Fp) -> Loose {
        Loose(x.0)
    }

    /// The sum with a b.
    #[inline(always)]
    pub fn with(self, a: Fp, b: Fp) -> Loose {
        Loose(self.0.wrapping_add(a.wide(b)))
    }

    /// The residue.
    #[inline(always)]
    pub fn reduce(self) -> Fp {
        Fp(fold(self.0))
    }
}

impl Mul for Fp {
    type Output = Fp;
    fn mul(self, b: Fp) -> Fp {
        Fp(fold(self.wide(b)))
    }
}

impl Fp {
    /// A number below 2^88 with the residue of the product.
    #[inline(always)]
    fn wide(self, b: Fp) -> u128 {
        let (a0, a1) = (self.0 as u64 as u128, self.0 >> 64);
        let (b0, b1) = (b.0 as u64 as u128, b.0 >> 64);
        let low = a0.wrapping_mul(b0);
        let middle = a0.wrapping_mul(b1).wrapping_add(a1.wrapping_mul(b0));
        // The product is the low word of low plus 2^64 times high, and high lies below 2^97.
        let high = (low >> 64).wrapping_add(middle).wrapping_add(a1.wrapping_mul(b1) << 64);
        let below = (low as u64 as u128) | ((high & 0xffff) << 64);
        below.wrapping_add((high >> 16).wrapping_mul(93))
    }
}

/// An element of K, lowest coefficient first.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(test, feature = "dealer"), derive(Debug))]
pub struct Ext(pub [Fp; 3]);

impl DefaultIsZeroes for Ext {}

impl Ext {
    /// Zero.
    pub const ZERO: Ext = Ext([Fp::ZERO; 3]);
    /// One.
    pub const ONE: Ext = Ext([Fp::ONE, Fp::ZERO, Fp::ZERO]);

    /// A residue as an element.
    pub fn of(x: Fp) -> Ext {
        Ext([x, Fp::ZERO, Fp::ZERO])
    }

    /// From three residues in a row.
    pub fn at(v: &[Fp], from: usize) -> Ext {
        Ext([v[from], v[from + 1], v[from + 2]])
    }

    /// The product with a residue.
    pub fn scale(self, x: Fp) -> Ext {
        Ext([self.0[0] * x, self.0[1] * x, self.0[2] * x])
    }

    /// The thirty bytes.
    pub fn encode(self, out: &mut Vec<u8>) {
        for c in 0..3 {
            self.0[c].encode(out);
        }
    }

    /// From thirty bytes that have been sent.
    pub fn decode(b: &[u8; EXT_BYTES]) -> Option<Ext> {
        let (mut out, mut fine) = ([Fp::ZERO; 3], true);
        for c in 0..3 {
            let mut w = [0u8; BYTES];
            w.copy_from_slice(&b[BYTES * c..BYTES * (c + 1)]);
            match Fp::decode(&w) {
                Some(x) => out[c] = x,
                None => fine = false,
            }
        }
        if fine { Some(Ext(out)) } else { None }
    }

    /// The next three values of a stream.
    pub fn draw(s: &mut Stream) -> Ext {
        let (a, b) = (Fp::draw(s), Fp::draw(s));
        Ext([a, b, Fp::draw(s)])
    }
}

impl Add for Ext {
    type Output = Ext;
    fn add(self, b: Ext) -> Ext {
        Ext([self.0[0] + b.0[0], self.0[1] + b.0[1], self.0[2] + b.0[2]])
    }
}

impl Sub for Ext {
    type Output = Ext;
    fn sub(self, b: Ext) -> Ext {
        Ext([self.0[0] - b.0[0], self.0[1] - b.0[1], self.0[2] - b.0[2]])
    }
}

impl Neg for Ext {
    type Output = Ext;
    fn neg(self) -> Ext {
        Ext::ZERO - self
    }
}

impl Mul for Ext {
    type Output = Ext;
    fn mul(self, b: Ext) -> Ext {
        let (a, b, three) = (self.0, b.0, Fp::small(3));
        Ext([
            a[0] * b[0] + three * (a[1] * b[2] + a[2] * b[1]),
            a[0] * b[1] + a[1] * b[0] + three * (a[2] * b[2]),
            a[0] * b[2] + a[1] * b[1] + a[2] * b[0],
        ])
    }
}

/// The weights of the public points xs in interpolation at x.
pub fn weights(xs: &[Fp], x: Fp) -> Vec<Fp> {
    let mut out = Vec::with_capacity(xs.len());
    for j in 0..xs.len() {
        let (mut above, mut below) = (Fp::ONE, Fp::ONE);
        for l in 0..xs.len() {
            if l != j {
                above = above * (x - xs[l]);
                below = below * (xs[j] - xs[l]);
            }
        }
        out.push(above * below.inverse());
    }
    out
}

/// The weight L_j of the place j among t places, with place j at the point j + 1, in interpolation at 0.
pub fn lagrange(t: usize, j: usize) -> Fp {
    let mut xs = Vec::with_capacity(t);
    for l in 0..t {
        xs.push(Fp::small(l as u64 + 1));
    }
    weights(&xs, Fp::ZERO)[j]
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;

    fn some() -> Vec<u128> {
        let mut s = pingo::hash::xof("pingo/test", &[b"fp"]);
        let mut out = vec![0, 1, 2, 92, 93, P / 2, P / 2 + 1, P - 2, P - 1, 1 << 64, (1 << 64) - 1, 1 << 79];
        out.extend((0..40).map(|_| Fp::draw(&mut s).0));
        out
    }

    #[test]
    fn operations_are_those_modulo_p() {
        let p = BigInt::from(P);
        let of = |x: BigInt| Fp(u128::try_from(((x % &p) + &p) % &p).unwrap());
        for &a in &some() {
            for &b in &some() {
                let (x, y) = (BigInt::from(a), BigInt::from(b));
                assert_eq!(Fp(a) + Fp(b), of(&x + &y));
                assert_eq!(Fp(a) - Fp(b), of(&x - &y));
                assert_eq!(Fp(a) * Fp(b), of(&x * &y));
            }
            let c = Fp(a).centred();
            assert!(c.unsigned_abs() <= P / 2 && Fp::signed(c) == Fp(a));
            assert!(a == 0 || Fp(a) * Fp(a).inverse() == Fp::ONE);
        }
        for x in [(1i128 << 120) - 1, 1 - (1i128 << 120), -1, -(P as i128)] {
            assert_eq!(Fp::signed(x), of(x.into()));
        }
    }

    #[test]
    fn one_form_in_bytes() {
        let bytes = |x: u128| <[u8; BYTES]>::try_from(&x.to_le_bytes()[..BYTES]).unwrap();
        assert_eq!(Fp::decode(&bytes(P - 1)), Some(Fp(P - 1)));
        assert_eq!(Fp::decode(&bytes(P)), None);
        assert_eq!((Fp::of_word(P - 1), Fp::of_word(P)), (Some(Fp(P - 1)), None));
    }

    #[test]
    fn the_cube_of_x_is_three() {
        let x = Ext([Fp::ZERO, Fp::ONE, Fp::ZERO]);
        assert_eq!(x * x * x, Ext::of(Fp::small(3)));
        let mut s = pingo::hash::xof("pingo/test", &[b"ext"]);
        let (a, b, c) = (Ext::draw(&mut s), Ext::draw(&mut s), Ext::draw(&mut s));
        assert_eq!((a * b) * c, a * (b * c));
        assert_eq!(a * (b + c), a * b + a * c);
    }
}
