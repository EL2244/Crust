//! What the unit tests share: a small seeded generator, and the true values behind ciphertexts.
use crate::bgv::{Ciphertext, Context, Halves, PRIMES, places};
use crate::kernel::{ROW, exponent, invm, mulm, power_of_generator, product};
use crate::memory::Limbs;
use crate::noise::Complex;
use crate::parallel::*;
use crate::plaintext::{DEGREE, ODD};
use crate::table::Row;
use num_bigint::{BigInt, BigUint, Sign};

/// SplitMix64. tests/common has the same for the integration tests, which cannot reach this private module.
pub struct Rng(pub u64);

impl Rng {
    pub fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, m: u64) -> u64 {
        ((u128::from(self.word()) * u128::from(m)) >> 64) as u64
    }

    /// Values 1 and -1 with the chance 1/m each, and else 0.
    pub fn ternary(&mut self, count: usize, m: u64) -> Vec<i64> {
        (0..count).map(|_| [1, -1].get(self.below(m) as usize).copied().unwrap_or(0)).collect()
    }

    /// Centred binomial values of variance 20.5, which is that of a row's error.
    pub fn error(&mut self, count: usize) -> Vec<i64> {
        let mut ones = || i64::from((self.word() >> 23).count_ones());
        (0..count).map(|_| ones() - ones()).collect()
    }

    /// A uniform half of a row.
    pub fn uniform(&mut self, row: &Row) -> Vec<u32> {
        (0..row.primes.len() * row.count).map(|j| self.below(row.primes[j / row.count]) as u32).collect()
    }

    /// A uniform pair on the primes of a level and some special primes.
    pub fn halves(&mut self, level: usize, special: usize) -> Halves {
        let on = places(level, special);
        let mut half =
            || Vec::from_iter((0..on.len() * DEGREE).map(|j| self.below(PRIMES[on[j / DEGREE]]) as u32));
        [half(), half()].map(|words| Limbs::from_words(&words))
    }
}

/// An integer as a float: its top 64 bits, rounded to nearest. The float may lie above or below it in size.
pub fn float(x: &BigInt) -> f64 {
    let shift = x.bits().saturating_sub(64);
    let size = u64::try_from(x.magnitude() >> shift).unwrap() as f64 * (shift as f64).exp2();
    if x.sign() == Sign::Minus { -size } else { size }
}

/// The centred values of residues modulo these primes, limb after limb.
pub fn centred_values(residues: &[u32], primes: &[u64]) -> Vec<BigInt> {
    let (q, count): (BigInt, _) =
        (primes.iter().map(|&p| BigInt::from(p)).product(), residues.len() / primes.len());
    let unit = |&p: &u64| &q / p * invm(product(primes.iter().copied().filter(|&o| o != p), p), p);
    let (units, half): (Vec<BigInt>, BigInt) = (primes.iter().map(unit).collect(), &q / 2);
    let value = |j: usize| {
        let sum =
            units.iter().enumerate().map(|(i, unit)| unit * residues[i * count + j]).sum::<BigInt>() % &q;
        if sum > half { sum - &q } else { sum }
    };
    (0..count).into_par_iter().map(value).collect()
}

/// Values modulo the product M of the primes at these places, one for each coefficient, on both sides of M/2 at
/// a distance of 2^-k to 2^(1 - k) times M, rounded down, for k from 26 to most.
pub fn near_ties(r: &mut Rng, at: &[usize], most: u64) -> Vec<BigInt> {
    let m: BigInt = at.iter().map(|&i| BigInt::from(PRIMES[i])).product();
    let value = |_| {
        let away = (&m * (r.word() | 1 << 63)) >> (63 + 26 + r.below(most - 25));
        if r.word() & 1 == 0 { (&m - 1) / 2 - away } else { (&m + 1) / 2 + away }
    };
    (0..DEGREE).map(value).collect()
}

/// The coefficients of pi^e (c0 + c1 sk), centred modulo the primes of the level. The key is given by
/// coefficient.
pub fn phase(cx: &Context, key: &[i64], ct: &Ciphertext) -> Vec<f64> {
    let mut residues = Vec::new();
    for (i, (c0, c1)) in ct.c[0].iter().zip(ct.c[1].iter()).enumerate() {
        let (kernel, mut limb) = (&cx.kernels[i], c0.to_vec());
        kernel.mac(&mut limb, c1, &cx.slots(key, &[i]));
        cx.scale_parts(&mut limb, i, cx.pi(ct.e, i));
        kernel.intt(&mut limb, invm(mulm(1, kernel.r(), PRIMES[i]), PRIMES[i]));
        residues.extend(limb);
    }
    centred_values(&residues, &PRIMES[..ct.level]).iter().map(float).collect()
}

/// The values of the basis elements of the main ring at embedding j.
pub fn basis_at(j: usize) -> Vec<Complex> {
    let odd = |n: usize, (r, stride): (usize, usize)| {
        Complex::root(power_of_generator(r, n / ROW / stride % (r - 1) + j / ROW / stride % (r - 1)), r)
    };
    let value = |n: usize| {
        ODD.iter().fold(Complex::root(exponent(j % ROW) * (n % ROW), 512), |a, &axis| a.mul(odd(n, axis)))
    };
    (0..DEGREE).map(value).collect()
}

/// The integer vector nearest to this direction at this norm.
pub fn scaled_to(direction: &[f64], norm: f64) -> Vec<i64> {
    let k = norm / direction.iter().map(|x| x * x).sum::<f64>().sqrt();
    direction.iter().map(|x| (x * k).round() as i64).collect()
}

/// The digest of lines of numbers that the Lean model states for its lists: h = 0; at each line h = 3^75 h + 1, then
/// for each number x, h = 3^75 h + x + 2, all modulo 2^127 - 1.
pub fn digest(lines: &[Vec<BigUint>]) -> BigUint {
    let m = (BigUint::from(1u8) << 127u32) - 1u32;
    let base = BigUint::from(3u8).pow(75);
    let mut h = BigUint::from(0u8);
    for line in lines {
        h = (&h * &base + 1u32) % &m;
        for x in line {
            h = (&h * &base + x + 2u32) % &m;
        }
    }
    h
}
