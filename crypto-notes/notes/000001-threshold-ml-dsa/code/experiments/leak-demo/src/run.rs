//! The experiment: many attempts under one key, and the error of the estimate.
use crate::attack::{Sums, unmask};
use crate::noise::{CUT, Widths, pair, unit};
use crate::signer::{Challenge, Public, assemble, commit, deal, derive, respond, weighted};
use crate::{ETA, K, L, Pair, TAU, VecK, VecL};
use mldsa::keccak::{Stream, Xof};
use mldsa::ring::{SignedPoly, challenge_times, vector_ntt};

/// The widths of the whole nonce, at which about 9 attempts in 10 give a valid signature.
pub const WIDTHS: Widths = Widths { one: 124000.0, two: 10500.0 };
/// One attempt in this many is finished as a signature, to count how many pass the verifier's bounds.
const SAMPLE: u64 = 32;
/// The rejection test of the control is exact within this many deviations of its statistic.
const REACH: f64 = 4.0;

/// A group of T signers of N under one key. Party T - 1 is honest, and the others follow the protocol and pool what
/// they see. The sum of their T - 1 nonce pieces is drawn at once.
pub struct Group {
    /// What all parties know.
    pub public: Public,
    /// The key, for the measure of the error and for the control's test.
    pub key: Pair,
    /// Whether a Gaussian test withholds responses (the control).
    pub reject: bool,
    t: usize,
    seed: [u8; 32],
    t_hat: VecK,
    honest_hat: VecL,
    own_hat: VecL,
}

/// What a number of attempts gave.
#[derive(Clone, Default)]
pub struct Tally {
    /// The insiders' sums.
    pub sums: Sums,
    /// The attempts made.
    pub attempts: u64,
    /// The attempts finished as signatures.
    pub finished: u64,
    /// Those of them within the verifier's bounds.
    pub valid: u64,
    /// The attempts in which the control's test was not exact, since its statistic passed the bound.
    pub capped: u64,
}

impl Tally {
    /// Adds the attempts of another batch.
    pub fn merge(&mut self, other: &Tally) {
        self.sums.merge(&other.sums);
        self.attempts += other.attempts;
        self.finished += other.finished;
        self.valid += other.valid;
        self.capped += other.capped;
    }
}

/// What the insiders hold after an attempt whose honest response was shown.
pub struct Shown {
    /// The challenge.
    pub challenge: Challenge,
    /// The honest response.
    pub z: VecL,
    /// The vector y + c s over the integers.
    pub x: Pair,
    /// The sum of their own nonce pieces.
    pub own: Pair,
}

/// The state of the estimate.
#[derive(Clone, Copy, Debug)]
pub struct Reading {
    /// The responses seen.
    pub count: u64,
    /// The root mean square of the error on s1.
    pub error_one: f64,
    /// The root mean square of the error on s2.
    pub error_two: f64,
    /// The error on s2 that the bound predicts, width / sqrt(tau T count).
    pub predicted_two: f64,
    /// The inner product of the estimate of s2 with s2, over the squared length of s2: 1 if the mean tends to the key,
    /// and 0 if it learns nothing.
    pub slope: f64,
    /// The coefficients of s2 that rounding gets wrong.
    pub wrong: usize,
}

fn inner(a: &[SignedPoly], b: &[SignedPoly]) -> f64 {
    a.iter().flatten().zip(b.iter().flatten()).map(|(&x, &y)| x as i64 * y as i64).sum::<i64>() as f64
}

impl Group {
    /// Deals a key from the seed.
    pub fn new(t: usize, n: usize, reject: bool, seed: [u8; 32]) -> Group {
        let (public, shares, key) = deal(t, n, &seed);
        let mut t_hat = public.t;
        vector_ntt(&mut t_hat, K);
        let (honest_hat, own_hat) = (weighted(&shares, t - 1..t, t), weighted(&shares, 0..t - 1, t));
        Group { public, key, reject, t, seed, t_hat, honest_hat, own_hat }
    }

    /// Gaussian rejection sampling on y + c s, as a trusted party that knows the key would run it. An accepted value
    /// has the distribution of y, which does not depend on the key, but for the cut of the sampler and for the
    /// attempts whose statistic passes the bound. The second result says whether it did.
    fn accepts(&self, y: &Pair, widths: Widths, challenge: &Challenge, stream: &mut Stream) -> (bool, bool) {
        let one = self.key.one.map(|s| challenge_times(&challenge.c, &s));
        let two = self.key.two.map(|s| challenge_times(&challenge.c, &s));
        // Rounding adds a twelfth to each variance.
        let (a, b) = (widths.one * widths.one + 1.0 / 12.0, widths.two * widths.two + 1.0 / 12.0);
        let ratio = -(inner(&y.one, &one) + inner(&one, &one) / 2.0) / a
            - (inner(&y.two, &two) + inner(&two, &two) / 2.0) / b;
        // The shift's length in deviations, for a typical challenge, with a tenth to spare.
        let length = inner(&self.key.one, &self.key.one) / a + inner(&self.key.two, &self.key.two) / b;
        let bound = REACH * 1.1 * (TAU as f64 * length).sqrt();
        let mut coin = [0; 8];
        stream.squeeze(&mut coin);
        let chance = (ratio - bound).exp();
        (unit(&coin) < chance, chance > 1.0)
    }

    /// The message of attempt number i.
    pub fn message(i: u64) -> [u8; 8] {
        i.to_le_bytes()
    }

    /// Attempt number i up to the honest response. It gives what the insiders compute from it, or nothing if the
    /// control's test withholds the response.
    pub fn shown(&self, i: u64, tally: &mut Tally) -> Option<Shown> {
        let share = 1.0 / self.t as f64;
        let mut stream = Xof::turbo_shake128(0x1f)
            .with(b"leak-demo/nonce")
            .with(&self.seed)
            .with(&i.to_le_bytes())
            .finish();
        let honest = pair(WIDTHS.part(share), &mut stream);
        let own = pair(WIDTHS.part(1.0 - share), &mut stream);
        let w = commit(&self.public, &honest);
        let challenge = derive(&self.public, &Group::message(i), &w, &commit(&self.public, &own));
        tally.attempts += 1;
        if self.reject {
            let (accepted, capped) = self.accepts(&honest, WIDTHS.part(share), &challenge, &mut stream);
            tally.capped += capped as u64;
            if !accepted {
                return None;
            }
        }
        let z = respond(&honest, &self.honest_hat, &challenge);
        let x = unmask(&self.public, &self.t_hat, &self.own_hat, &challenge, &w, &z);
        Some(Shown { challenge, z, x, own })
    }

    /// Attempt number i. It gives the signature if the attempt was finished and is valid.
    pub fn attempt(&self, i: u64, finish: bool, tally: &mut Tally) -> Option<Vec<u8>> {
        let Shown { challenge, z, x, own } = self.shown(i, tally)?;
        tally.sums.absorb(&challenge, &x);
        if !finish {
            return None;
        }
        let sig = assemble(&self.public, &challenge, &z, &respond(&own, &self.own_hat, &challenge));
        tally.finished += 1;
        tally.valid += sig.is_some() as u64;
        sig
    }

    /// The attempts first, first + step and so on, below upto.
    pub fn batch(&self, first: u64, upto: u64, step: u64) -> Tally {
        let mut part = Tally::default();
        for i in (first..upto).step_by(step as usize) {
            self.attempt(i, i % SAMPLE == 0, &mut part);
        }
        part
    }

    /// Holds the estimate against the key.
    pub fn read(&self, sums: &Sums) -> Reading {
        let error = |first: usize, part: &[SignedPoly]| {
            let gaps = (0..part.len() * 256)
                .map(|i| sums.mean(first + i / 256, i % 256) - part[i / 256][i % 256] as f64);
            (gaps.map(|g| g * g).sum::<f64>() / (part.len() * 256) as f64).sqrt()
        };
        let along: f64 = (0..K * 256)
            .map(|i| sums.mean(L + i / 256, i % 256) * self.key.two[i / 256][i % 256] as f64)
            .sum();
        let rounded = sums.rounded();
        Reading {
            count: sums.count,
            error_one: error(0, &self.key.one),
            error_two: error(L, &self.key.two),
            predicted_two: WIDTHS.two / (TAU as f64 * self.t as f64 * sums.count as f64).sqrt(),
            slope: along / inner(&self.key.two, &self.key.two),
            wrong: rounded
                .iter()
                .flatten()
                .zip(self.key.two.iter().flatten())
                .filter(|(a, b)| a != b)
                .count(),
        }
    }
}

/// The number of responses after which the proved bound on the chance that rounding fails is 1/2, for T signers.
pub fn proved_count(t: usize) -> f64 {
    let (tau, width) = (TAU as f64, WIDTHS.two / (t as f64).sqrt());
    let square = width * width + 1.0 / 12.0;
    let below = 8.0 * square + 16.0 * tau * ETA * ETA + 2.0 * tau * (CUT * width + tau * ETA);
    (4.0 * (K * 256) as f64).ln() * below / tau
}
