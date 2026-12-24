//! What the integration tests share: a seeded source of integers, secrets, and rows under them.
#![allow(dead_code)]
use graupel_fhe::dealer::{Dealer, lock_row, main_key_fits, opening_key_fits};
use graupel_fhe::lock::LOCK_KEYS;
use graupel_fhe::model::Model;
use graupel_fhe::opening::{self, Ciphertext, LOCK_KEY_LEN, Ring, Words};
use graupel_fhe::sample::{Sample, ScalarSample};
use graupel_fhe::table::{Row, RowKind, main_rows};
use graupel_fhe::{DEGREE, Evaluator, P, STREAM_LEN, STREAMS};
use num_bigint::BigInt;

/// SplitMix64. It uses integers alone, so that each platform draws the same values.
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

    /// Uniform integers of size at most most.
    pub fn small(&mut self, count: usize, most: i64) -> Vec<i64> {
        (0..count).map(|_| self.below(2 * most as u64 + 1) as i64 - most).collect()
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

    /// The public vectors of a block.
    pub fn vectors(&mut self) -> Vec<u16> {
        (0..STREAMS * STREAM_LEN).map(|_| self.below(P) as u16).collect()
    }
}

/// The secrets of a table.
pub struct Secrets {
    pub main: Vec<i64>,
    pub opening: Vec<i64>,
    pub lock_keys: Vec<i64>,
    pub signing: Vec<i64>,
    pub gamma: Vec<i64>,
}

impl Secrets {
    pub fn draw(seed: u64) -> Self {
        let mut r = Rng(seed);
        let (main, opening) = (r.ternary(DEGREE, 32), r.ternary(opening::DEGREE, 4));
        assert!(main_key_fits(&main) && opening_key_fits(&opening));
        // s1 is drawn wider than the stock law (-15..15 against -4..4), within the bound of 32 that the
        // conjugate rows take, and s2 narrower (-3..3), so products u are smaller than a stock key gives.
        let signing = [r.small(1_280, 15), r.small(1_536, 3)].concat();
        let (lock_keys, gamma) = (r.ternary(LOCK_KEYS * LOCK_KEY_LEN, 4), r.small(128, 1 << 30));
        Self { main, opening, lock_keys, signing, gamma }
    }

    pub fn dealer(&self) -> Dealer {
        Dealer::new(&self.main, &self.opening, &self.signing, &self.gamma)
    }

    /// The error of a row, or the short value of a seed row, whose deviation is about 284.
    pub fn small(row: &Row) -> Vec<i64> {
        let mut r = Rng(row
            .kind
            .label()
            .bytes()
            .fold(row.number as u64, |a, b| a.wrapping_mul(257).wrapping_add(b.into())));
        if row.kind == RowKind::Seed { r.small(row.count, 492) } else { r.error(row.count) }
    }

    /// Both halves of a row of the main ring.
    pub fn row(dealer: &Dealer, row: &Row, r: &mut Rng) -> [Vec<u32>; 2] {
        let uniform = r.uniform(row);
        [dealer.stored(row, &uniform, &Self::small(row)), uniform]
    }

    /// An evaluator on a table under these secrets.
    pub fn evaluator(&self, r: &mut Rng) -> Evaluator {
        let dealer = self.dealer();
        Evaluator::load(&mut |row| Some(Self::row(&dealer, row, r))).unwrap()
    }

    /// The model on the values of the seed rows.
    pub fn model(&self) -> Model {
        let seed_rows = main_rows().into_iter().filter(|row| row.kind == RowKind::Seed);
        Model::new(&Vec::from_iter(seed_rows.map(|row| Self::small(&row))))
    }

    /// Both halves of a lock row.
    pub fn lock_row(&self, row: &Row, r: &mut Rng) -> [Vec<u32>; 2] {
        let (uniform, key) =
            (r.uniform(row), &self.lock_keys[row.number / 4 * LOCK_KEY_LEN..][..LOCK_KEY_LEN]);
        [lock_row(row, &self.opening, key, &uniform, &Self::small(row)), uniform]
    }

    /// A sample at the opening key, by schoolbook products.
    pub fn apply(&self, sample: &Sample) -> Vec<u32> {
        let mut out = Vec::new();
        for ((beta, alpha), p) in
            sample.beta.chunks(256).zip(sample.alpha.chunks(opening::DEGREE)).zip(opening::PRIMES)
        {
            let mut sum = Vec::from_iter(beta.iter().map(|&x| i64::from(x)));
            for (at, &s) in self.opening.iter().enumerate().filter(|(_, s)| **s != 0) {
                for (i, &a) in alpha[at / 256 * 256..][..256].iter().enumerate() {
                    let power = at % 256 + i;
                    sum[power % 256] += i64::from(a) * if power < 256 { s } else { -s };
                }
            }
            out.extend(sum.iter().map(|x| x.rem_euclid(p as i64) as u32));
        }
        out
    }

    /// A scalar sample at the opening key.
    pub fn apply_scalar(&self, sample: &ScalarSample) -> Vec<u32> {
        let limb = |((&constant, weights), p): ((&u32, &[u32]), u64)| {
            let sum: i64 = weights.iter().zip(&self.opening).map(|(&w, s)| i64::from(w) * s).sum();
            (sum + i64::from(constant)).rem_euclid(p as i64) as u32
        };
        sample
            .constant
            .iter()
            .zip(sample.weights.chunks(opening::DEGREE))
            .zip(opening::PRIMES)
            .map(limb)
            .collect()
    }

    /// The phase c0 + c1 ok of a ciphertext under the opening key, in slots.
    pub fn phase(&self, ring: &Ring, ct: &Ciphertext) -> Words {
        let mut phase = ct.c0.clone();
        ring.add(&mut phase, &ring.mul(&ct.c1, &ring.from_integers(&self.opening)));
        phase
    }
}

/// Q, the product of the six primes of the small ring.
pub fn modulus() -> BigInt {
    opening::PRIMES.iter().map(|&p| BigInt::from(p)).product()
}

/// The values in [0, Q) of six limbs of residues.
pub fn whole(residues: &[u32]) -> Vec<BigInt> {
    let (q, count) = (modulus(), residues.len() / opening::LIMBS);
    let unit = |&p: &u64| {
        let (p, other) = (BigInt::from(p), &q / p);
        &other * other.modpow(&(&p - 2), &p)
    };
    let units = Vec::from_iter(opening::PRIMES.iter().map(unit));
    (0..count)
        .map(|j| units.iter().enumerate().map(|(i, u)| u * residues[i * count + j]).sum::<BigInt>() % &q)
        .collect()
}

/// The distance on the circle from x / Q to value / m.
pub fn distance(x: &BigInt, value: i64, m: u64) -> f64 {
    let circle = modulus() * m;
    let gap: BigInt = ((x * m - modulus() * value) % &circle + &circle) % &circle;
    let gap: BigInt = (gap.clone().min(&circle - gap) << 300) / circle;
    let shift = gap.bits().saturating_sub(64);
    u64::try_from(gap >> shift).unwrap() as f64 * (shift as f64 - 300.0).exp2()
}

/// The coefficients of a(X) b(X^-1) in Z[X]/(X^256 + 1).
pub fn correlate(a: &[i64], b: &[i64]) -> Vec<i64> {
    let term = |k: usize, j: usize| if j + k < 256 { a[j + k] * b[j] } else { -a[j + k - 256] * b[j] };
    (0..256).map(|k| (0..256).map(|j| term(k, j)).sum()).collect()
}

pub fn dot(a: &[i64], b: &[i64]) -> i64 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

pub fn bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|x| x.to_le_bytes()).collect()
}
