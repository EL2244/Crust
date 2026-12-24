//! Signed integers of 192 bits, for values mod Q1 and for the sums that pass 128 bits. Arithmetic wraps mod
//! 2^192, with no branch and no division on a value. Shifts take public counts, and tests give masks of all
//! ones or all zeros.

/// A signed integer of 192 bits in two's complement, low word first.
#[derive(Clone, Copy, Default)]
#[cfg_attr(any(test, feature = "testing"), derive(Debug, PartialEq))]
pub struct I192(pub [u64; 3]);

impl zeroize::DefaultIsZeroes for I192 {}

/// The sum of two words and a carry, with the carry out.
#[inline(always)]
const fn carried(a: u64, b: u64, carry: u64) -> (u64, u64) {
    let sum = (a as u128).wrapping_add(b as u128).wrapping_add(carry as u128);
    (sum as u64, (sum >> 64) as u64)
}

impl I192 {
    pub const ZERO: Self = Self([0; 3]);
    pub const ONE: Self = Self([1, 0, 0]);

    pub const fn from_i64(x: i64) -> Self {
        let sign = (x >> 63) as u64;
        Self([x as u64, sign, sign])
    }

    pub const fn from_i128(x: i128) -> Self {
        Self([x as u64, (x >> 64) as u64, (x >> 127) as u64])
    }

    /// 2^k, for k below 191.
    pub const fn pow2(k: u32) -> Self {
        assert!(k < 191, "2^k fits a signed integer of 192 bits");
        let mut words = [0; 3];
        words[(k / 64) as usize] = 1 << (k % 64);
        Self(words)
    }

    /// The low 64 bits, read with a sign.
    pub const fn low_i64(self) -> i64 {
        self.0[0] as i64
    }

    /// The low 128 bits, read with a sign.
    pub const fn low_i128(self) -> i128 {
        (self.0[0] as u128 | (self.0[1] as u128) << 64) as i128
    }

    pub const fn add(self, other: Self) -> Self {
        let (a, c) = carried(self.0[0], other.0[0], 0);
        let (b, c) = carried(self.0[1], other.0[1], c);
        let (d, _) = carried(self.0[2], other.0[2], c);
        Self([a, b, d])
    }

    pub const fn negate(self) -> Self {
        Self::ZERO.sub(self)
    }

    /// The sum with the other's bits flipped, plus one.
    pub const fn sub(self, other: Self) -> Self {
        let (a, c) = carried(self.0[0], !other.0[0], 1);
        let (b, c) = carried(self.0[1], !other.0[1], c);
        let (d, _) = carried(self.0[2], !other.0[2], c);
        Self([a, b, d])
    }

    /// The product with an unsigned word, mod 2^192.
    pub const fn mul_u64(self, k: u64) -> Self {
        let a = self.0[0] as u128 * k as u128;
        let b = (self.0[1] as u128 * k as u128).wrapping_add(a >> 64);
        let c = (self.0[2] as u128).wrapping_mul(k as u128).wrapping_add(b >> 64);
        Self([a as u64, b as u64, c as u64])
    }

    /// The product with a signed word, mod 2^192. A negative k is 2^64 + k less 2^64.
    pub const fn mul_i64(self, k: i64) -> Self {
        let whole = self.mul_u64(k as u64);
        // The shifted copy is 2^64 times self, taken away where k is negative, with no branch.
        let mask = core::hint::black_box((k >> 63) as u64);
        whole.sub(Self([0, self.0[0] & mask, self.0[1] & mask]))
    }

    /// The product with a signed i128, mod 2^192.
    pub const fn mul_i128(self, k: i128) -> Self {
        let low = self.mul_u64(k as u64);
        let high = self.mul_i64((k >> 64) as i64);
        low.add(Self([0, high.0[0], high.0[1]]))
    }

    /// self times 2^k, for a public k below 192.
    pub const fn shl(self, k: u32) -> Self {
        let [a, b, c] = self.0;
        let (words, bits) = (k / 64, k % 64);
        let moved = match words {
            0 => [a, b, c],
            1 => [0, a, b],
            _ => [0, 0, a],
        };
        if bits == 0 {
            return Self(moved);
        }
        Self([
            moved[0] << bits,
            moved[1] << bits | moved[0] >> (64 - bits),
            moved[2] << bits | moved[1] >> (64 - bits),
        ])
    }

    /// self over 2^k, rounded down, for a public k below 192.
    pub const fn shr(self, k: u32) -> Self {
        let [a, b, c] = self.0;
        let sign = ((c as i64) >> 63) as u64;
        let (words, bits) = (k / 64, k % 64);
        let moved = match words {
            0 => [a, b, c],
            1 => [b, c, sign],
            _ => [c, sign, sign],
        };
        if bits == 0 {
            return Self(moved);
        }
        let top = ((moved[2] as i64) >> bits) as u64;
        Self([moved[0] >> bits | moved[1] << (64 - bits), moved[1] >> bits | moved[2] << (64 - bits), top])
    }

    /// self over 2^k, rounded with halves up, for a public k from 1.
    pub const fn rounded(self, k: u32) -> Self {
        self.add(Self::pow2(k - 1)).shr(k)
    }

    /// All ones if the value is negative, and else 0.
    pub const fn sign(self) -> u64 {
        ((self.0[2] as i64) >> 63) as u64
    }

    /// a where the mask is all ones, and b where it is 0.
    pub const fn select(mask: u64, a: Self, b: Self) -> Self {
        let mask = core::hint::black_box(mask);
        Self([
            b.0[0] ^ (mask & (a.0[0] ^ b.0[0])),
            b.0[1] ^ (mask & (a.0[1] ^ b.0[1])),
            b.0[2] ^ (mask & (a.0[2] ^ b.0[2])),
        ])
    }

    /// All ones if the size lies above a bound of 0 or more, and else 0, for sizes and bounds below 2^190.
    pub const fn above(self, bound: Self) -> u64 {
        bound.sub(self).sign() | bound.add(self).sign()
    }

    /// All ones if self < other, for values whose difference fits, and else 0.
    pub const fn less(self, other: Self) -> u64 {
        self.sub(other).sign()
    }

    /// The count of bits of a public value that is not negative.
    pub const fn bits(self) -> u32 {
        let x = self;
        if x.0[2] != 0 {
            128 + 64 - x.0[2].leading_zeros()
        } else if x.0[1] != 0 {
            64 + 64 - x.0[1].leading_zeros()
        } else {
            64 - x.0[0].leading_zeros()
        }
    }
}
