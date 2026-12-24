//! The field of P = 2^255 - 19, in four words of 64 bits. No branch or index depends on a value.
use core::hint::black_box;
use core::ops::Add;
use core::ops::Mul;
use core::ops::Neg;
use core::ops::Sub;
use zeroize::Zeroize;

/// An element, kept below P. The test for equality may end early, so it serves public values alone.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(any(test, feature = "dealer"), derive(Debug))]
pub struct Fe([u64; 4]);

const P: [u64; 4] = [u64::MAX - 18, u64::MAX, u64::MAX, u64::MAX >> 1];

/// a + b + carry, and the carry out.
#[inline(always)]
fn adc(a: u64, b: u64, carry: u64) -> (u64, u64) {
    let t = a as u128 + b as u128 + carry as u128;
    (t as u64, (t >> 64) as u64)
}

/// a - b - borrow, and the borrow out.
#[inline(always)]
fn sbb(a: u64, b: u64, borrow: u64) -> (u64, u64) {
    let t = (a as u128).wrapping_sub(b as u128 + borrow as u128);
    (t as u64, (t >> 127) as u64)
}

/// x mod P for x below 2P.
#[inline(always)]
fn once(x: [u64; 4]) -> [u64; 4] {
    let mut less = [0u64; 4];
    let mut borrow = 0;
    for i in 0..4 {
        (less[i], borrow) = sbb(x[i], P[i], borrow);
    }
    let keep = black_box(borrow.wrapping_neg());
    let mut out = [0u64; 4];
    for i in 0..4 {
        out[i] = less[i] ^ (keep & (less[i] ^ x[i]));
    }
    out
}

/// x + P mod 2^256 if the bit is set, else x.
#[inline(always)]
fn raised(mut x: [u64; 4], bit: u64) -> [u64; 4] {
    let back = black_box(bit.wrapping_neg());
    let mut carry = 0;
    for i in 0..4 {
        (x[i], carry) = adc(x[i], P[i] & back, carry);
    }
    x
}

/// x + 2^256 top mod P, for top below 2^58.
#[inline(always)]
fn fold(mut x: [u64; 4], top: u64) -> [u64; 4] {
    let mut carry = black_box((top << 1) | (x[3] >> 63)).wrapping_mul(19);
    x[3] &= u64::MAX >> 1;
    for i in 0..4 {
        (x[i], carry) = adc(x[i], carry, 0);
    }
    once(x)
}

impl Fe {
    /// Zero.
    pub const ZERO: Fe = Fe([0; 4]);
    /// One.
    pub const ONE: Fe = Fe([1, 0, 0, 0]);

    /// A word as an element.
    pub const fn small(x: u64) -> Fe {
        Fe([x, 0, 0, 0])
    }

    /// A signed integer modulo P.
    pub fn signed(x: i128) -> Fe {
        let minus = black_box((x >> 127) as u64);
        // x + 2^256 for a negative x, less 2^256 = 38.
        let wide = Fe(fold([x as u64, (x >> 64) as u64, minus, minus], 0));
        wide - Fe::small(38 & minus)
    }

    /// The low 255 bits of four words, modulo P.
    pub fn of_words(mut w: [u64; 4]) -> Fe {
        w[3] &= u64::MAX >> 1;
        Fe(once(w))
    }

    /// An unsigned integer of eight words, from the lowest, modulo P.
    #[inline(always)]
    pub fn of_wide(t: &[u64; 8]) -> Fe {
        let mut low = [0u64; 4];
        let mut carry = 0u64;
        for i in 0..4 {
            let x = t[i] as u128 + 38 * t[i + 4] as u128 + carry as u128;
            low[i] = x as u64;
            carry = (x >> 64) as u64;
        }
        Fe(fold(low, carry))
    }

    /// The low 255 bits of 32 bytes, modulo P: a piece or a coin from a stream.
    pub fn of_stream(b: &[u8; 32]) -> Fe {
        Fe::of_words(words(b))
    }

    /// The element that 32 public bytes encode, if they are below P.
    pub fn decode(b: &[u8; 32]) -> Option<Fe> {
        let w = words(b);
        let x = Fe::of_words(w);
        if x.0 == w { Some(x) } else { None }
    }

    /// The four words, from the lowest.
    pub fn words(&self) -> [u64; 4] {
        self.0
    }

    /// 32 bytes, low end first.
    pub fn encode(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..4 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.0[i].to_le_bytes());
        }
        out
    }

    /// The inverse, as the power P - 2; zero for zero.
    pub fn inverse(&self) -> Fe {
        let mut out = Fe::ONE;
        for i in (0..255).rev() {
            out = out * out;
            // P - 2 = 2^255 - 21 has a zero at bits 2 and 4 only.
            if i != 2 && i != 4 {
                out = out * *self;
            }
        }
        out
    }
}

fn words(b: &[u8; 32]) -> [u64; 4] {
    let mut w = [0u64; 4];
    for i in 0..32 {
        w[i / 8] |= (b[i] as u64) << (8 * (i % 8));
    }
    w
}

impl Add for Fe {
    type Output = Fe;
    #[inline(always)]
    fn add(self, b: Fe) -> Fe {
        let mut out = [0u64; 4];
        let mut carry = 0;
        for i in 0..4 {
            (out[i], carry) = adc(self.0[i], b.0[i], carry);
        }
        Fe(once(out))
    }
}

// The mask that adds P back is a bitwise and.
#[allow(clippy::suspicious_arithmetic_impl)]
impl Sub for Fe {
    type Output = Fe;
    #[inline(always)]
    fn sub(self, b: Fe) -> Fe {
        let mut out = [0u64; 4];
        let mut borrow = 0;
        for i in 0..4 {
            (out[i], borrow) = sbb(self.0[i], b.0[i], borrow);
        }
        Fe(raised(out, borrow))
    }
}

impl Neg for Fe {
    type Output = Fe;
    fn neg(self) -> Fe {
        Fe::ZERO - self
    }
}

impl Mul for Fe {
    type Output = Fe;
    #[inline(always)]
    fn mul(self, b: Fe) -> Fe {
        let mut t = [0u64; 8];
        for i in 0..4 {
            let mut carry = 0u64;
            for j in 0..4 {
                let x = self.0[i] as u128 * b.0[j] as u128 + t[i + j] as u128 + carry as u128;
                t[i + j] = x as u64;
                carry = (x >> 64) as u64;
            }
            t[i + 4] = carry;
        }
        Fe::of_wide(&t)
    }
}

impl Zeroize for Fe {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_bigint::Sign;

    fn big(x: Fe) -> BigInt {
        BigInt::from_bytes_le(Sign::Plus, &x.encode())
    }

    #[test]
    fn arithmetic_matches_big_integers() {
        let p: BigInt = (BigInt::from(1) << 255) - 19;
        let reduce = |x: BigInt| ((x % &p) + &p) % &p;
        let mut d = glaze::draw::Draw::new("pingo/test", &[b"field"]);
        let mut all = vec![Fe::ZERO, Fe::ONE, -Fe::ONE, -Fe::small(19), Fe::of_words([u64::MAX; 4])];
        all.extend((0..40).map(|_| Fe::of_stream(&d.key())));
        for &a in &all {
            for &b in &all {
                assert_eq!(big(a + b), reduce(big(a) + big(b)));
                assert_eq!(big(a - b), reduce(big(a) - big(b)));
                assert_eq!(big(a * b), reduce(big(a) * big(b)));
            }
            assert!(a == Fe::ZERO || a * a.inverse() == Fe::ONE);
            assert_eq!(Fe::decode(&a.encode()), Some(a));
        }
        for x in [0, 1, -1, -37, -38, -39, i128::MAX, i128::MIN, 1 << 100, -(1 << 100)] {
            assert_eq!(big(Fe::signed(x)), reduce(BigInt::from(x)));
        }
        assert_eq!(big(Fe::of_wide(&[u64::MAX; 8])), reduce((BigInt::from(1) << 512) - 1));
        let mut top = (-Fe::ONE).encode();
        top[0] += 1;
        assert_eq!(Fe::decode(&top), None);
        assert_eq!(Fe::decode(&[0xff; 32]), None);
    }
}
