//! The four primes of the ciphertext modulus Q1, the prime P in the same form, and the moduli that the primes
//! make. No operation branches on a value.
use super::I192;
use crate::field::{P, if_negative};
use crate::hash::Stream;
use crate::secret::Secret;
use crate::wire::Vector;

/// A prime below 2^62 that is 1 mod 4, with the constants of Montgomery's reduction.
#[derive(Clone, Copy)]
pub struct Prime {
    pub value: u64,
    pub bits: u32,
    /// The inverse of the prime mod 2^64.
    inverse: u64,
    /// 2^(48 i + 64) mod the prime for i < 4, and 2^128, as integers of least size.
    digits: [u64; 4],
    square: u64,
}

/// The primes of Q1 by their numbers from 0. Each is 17 mod 32, so Z^N + 1 splits into only eight factors mod each prime,
/// and products go through the auxiliary primes of evals.rs.
pub const PRIMES: [Prime; 4] = [
    Prime::new(1_125_899_906_842_033),
    Prime::new(17_179_869_041),
    Prime::new(17_179_868_977),
    Prime::new(70_368_744_176_561),
];

/// The most tries of one draw by rejection. A try fails with a chance under 1/2, so a uniform stream meets this cap
/// with a chance under 2^-1000. The draw then gives a fixed value.
pub const TRIES: usize = 1_024;

/// P, the modulus of shared values.
pub const FIELD: Prime = Prime::new(P);

/// x^e mod p, for public numbers.
pub const fn power(mut x: u64, mut e: u64, p: u64) -> u64 {
    let mut result = 1;
    x %= p;
    while e > 0 {
        if e & 1 == 1 {
            result = (result as u128 * x as u128 % p as u128) as u64;
        }
        x = (x as u128 * x as u128 % p as u128) as u64;
        e >>= 1;
    }
    result
}

/// The product of an integer with a word that is read with its sign.
#[inline(always)]
pub fn product(x: i64, residue: u64) -> i128 {
    (x as i128).wrapping_mul(residue as i64 as i128)
}

/// The integer of least size with the residue 2^e, as a word.
const fn least_power(e: u64, p: u64) -> u64 {
    let x = power(2, e, p);
    if x > p / 2 { x.wrapping_sub(p) } else { x }
}

impl Prime {
    pub const fn new(value: u64) -> Self {
        assert!(value % 4 == 1 && value < 1 << 62, "if_negative serves the prime");
        let (mut inverse, mut i) = (value, 0);
        while i < 5 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(value.wrapping_mul(inverse)));
            i += 1;
        }
        let digits = [
            least_power(64, value),
            least_power(112, value),
            least_power(160, value),
            least_power(208, value),
        ];
        Self { value, bits: 64 - value.leading_zeros(), inverse, digits, square: least_power(128, value) }
    }

    /// x plus the prime if x is negative, for x of size below 2^62.
    #[inline(always)]
    pub fn raise(self, x: i64) -> u64 {
        (x as u64).wrapping_add(if_negative(x as u64, self.value))
    }

    #[inline(always)]
    pub fn add(self, a: u64, b: u64) -> u64 {
        self.raise(a.wrapping_add(b).wrapping_sub(self.value) as i64)
    }

    #[inline(always)]
    pub fn sub(self, a: u64, b: u64) -> u64 {
        self.raise(a.wrapping_sub(b) as i64)
    }

    /// x/2^64 mod the prime, for x of size below 2^63 times the prime.
    #[inline(always)]
    pub fn shrink(self, x: i128) -> u64 {
        let multiple = product((x as u64).wrapping_mul(self.inverse) as i64, self.value);
        self.raise((x.wrapping_sub(multiple) >> 64) as i64)
    }

    /// x 2^64 mod the prime, the form of a factor whose products go through shrink.
    #[inline(always)]
    pub fn grow(self, x: u64) -> u64 {
        self.shrink(product(x as i64, self.square))
    }

    pub fn mul(self, a: u64, b: u64) -> u64 {
        self.shrink(product(a as i64, self.grow(b)))
    }

    /// The residue of an integer.
    #[inline(always)]
    pub fn of(self, x: i64) -> u64 {
        self.shrink(product(x, self.digits[0]))
    }

    /// The residue of an integer of size below 2^126, from two words that both carry a sign.
    #[inline(always)]
    pub fn of_wide(self, x: i128) -> u64 {
        let (high, low) = ((x.wrapping_add(1 << 63) >> 64) as i64, x as i64);
        self.shrink(product(high, self.square).wrapping_add(product(low, self.digits[0])))
    }

    /// The residue of an integer of 192 bits, from four digits of 48 bits, the last with a sign.
    pub fn of_big(self, x: I192) -> u64 {
        let mut sum = product(x.shr(144).low_i64(), self.digits[3]);
        for i in 0..3 {
            sum = sum.wrapping_add(product(x.shr(48 * i as u32).low_i64() & ((1 << 48) - 1), self.digits[i]));
        }
        self.shrink(sum)
    }

    /// A uniform residue, by rejection. Which words were refused says nothing of the one that is kept.
    pub fn draw(self, stream: &mut Stream) -> u64 {
        let (mut bytes, mut x, mut refused) = (Secret::new([0u8; 8]), 0, true);
        let mut room = TRIES;
        while refused && room > 0 {
            stream.fill(&mut bytes[..(self.bits as usize + 7) / 8]);
            x = u64::from_le_bytes(*bytes) & u64::MAX >> (64 - self.bits);
            refused = ct::open(x >= self.value);
            room -= 1;
        }
        if refused { 0 } else { x }
    }

    /// The integer of least size with this residue.
    #[inline(always)]
    pub fn centre(self, x: u64) -> i64 {
        x.wrapping_sub(if_negative((self.value / 2).wrapping_sub(x), self.value)) as i64
    }
}

/// A product of consecutive primes of Q1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Modulus {
    /// All four primes, 164 bits.
    Q1,
    /// Primes 0 to 2, for the joint product key.
    Q2,
    /// Primes 1 and 2, for the escrow and the commitment.
    Q3,
    /// Primes 1 to 3. A ciphertext is a multiple of prime 0 and travels divided by it.
    Rest,
}

/// What lifts residues to an integer in mixed radix, for the primes of one modulus in order.
struct Garner {
    /// At place g the product of the primes before g.
    before: [I192; 4],
    /// At place (g, i) the product of the primes before i over that of the primes before g, grown mod prime
    /// g.
    ratios: [[u64; 4]; 4],
    value: I192,
}

const fn garner(modulus: Modulus) -> Garner {
    let (first, count) = (modulus.first(), modulus.count());
    let (mut before, mut ratios, mut value, mut g) = ([I192::ZERO; 4], [[0; 4]; 4], I192::ONE, 0);
    while g < count {
        let p = PRIMES[first + g].value;
        before[g] = value;
        value = value.mul_u64(p);
        // Divide 2^64 by all primes before g, and then multiply them back one by one.
        let (mut ratio, mut i) = (power(2, 64, p), 0);
        while i < g {
            ratio = (ratio as u128 * power(PRIMES[first + i].value, p - 2, p) as u128 % p as u128) as u64;
            i += 1;
        }
        i = 0;
        while i < g || i == 0 {
            ratios[g][i] = ratio;
            ratio = (ratio as u128 * PRIMES[first + i].value as u128 % p as u128) as u64;
            i += 1;
        }
        g += 1;
    }
    Garner { before, ratios, value }
}

static GARNER: [Garner; 4] =
    [garner(Modulus::Q1), garner(Modulus::Q2), garner(Modulus::Q3), garner(Modulus::Rest)];

impl Modulus {
    /// The number of its first prime, and the count of its primes.
    pub const fn first(self) -> usize {
        match self {
            Self::Q1 | Self::Q2 => 0,
            Self::Q3 | Self::Rest => 1,
        }
    }

    pub const fn count(self) -> usize {
        match self {
            Self::Q1 => 4,
            Self::Q2 | Self::Rest => 3,
            Self::Q3 => 2,
        }
    }

    /// The number after that of its last prime.
    pub const fn end(self) -> usize {
        self.first() + self.count()
    }

    /// Whether each prime of the other modulus is one of this one's.
    pub const fn holds(self, other: Self) -> bool {
        self.first() <= other.first() && other.end() <= self.end()
    }

    pub const fn value(self) -> I192 {
        GARNER[self as usize].value
    }

    /// The value in [0, modulus) with these residues, given from the modulus's first prime on.
    #[inline]
    pub fn value_of(self, residues: [u64; 4]) -> I192 {
        let (garner, mut digits, mut value) = (&GARNER[self as usize], [0; 4], I192::ZERO);
        for g in 0..self.count() {
            let mut rest = product(residues[g] as i64, garner.ratios[g][0]);
            for i in 0..g {
                rest = rest.wrapping_sub(product(digits[i] as i64, garner.ratios[g][i]));
            }
            digits[g] = PRIMES[self.first() + g].shrink(rest);
            value = value.add(garner.before[g].mul_u64(digits[g]));
        }
        value
    }

    /// The integer of least size with the residue of a value in [0, modulus).
    pub fn centre(self, x: I192) -> I192 {
        let m = self.value();
        x.sub(I192::select(m.shr(1).sub(x).sign(), m, I192::ZERO))
    }

    /// The wire form of this many values: one vector of residues for each prime.
    pub fn vectors(self, count: usize) -> Vec<Vector> {
        let mut vectors = Vec::new();
        for g in self.first()..self.end() {
            vectors.push(Vector { count, bits: PRIMES[g].bits, modulus: PRIMES[g].value });
        }
        vectors
    }
}
