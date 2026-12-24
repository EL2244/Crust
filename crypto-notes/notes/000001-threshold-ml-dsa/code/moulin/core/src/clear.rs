//! The signing layer in the clear: one party holds every value, and no engine runs. Tests compare the protocols with
//! these plain forms, and the demo signs with them. Nothing here is constant-time, and the generator is no secret.
use crate::dist::{self, BITS, BLOCK, CANDIDATE_BITS, COORDINATES, NOISE_BITS, NUMBER_BITS, NUMBERS, SIGNS};
use crate::field::{Fp, Fq, P, Q, Scalar};
use crate::fips::{LEN_K, LEN_L, Matrix, PublicKey};
use crate::gauss::{key::DrawKey, wide, widths::Gaussian};
use crate::params::{KeyDist, POLYNOMIALS, Params, WIDE_KEY_SIGNS, WIDE_S1, WIDE_S2};
use crate::pick::{self, OffsetTable};
use crate::{hadamard, lift, ntt, statistic};

const N: usize = 256;

/// xorshift64*.
pub struct Rng(u64);

impl Rng {
    /// A generator from a seed.
    pub fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    /// The next count bits, for count from 1 to 64.
    pub fn bits(&mut self, count: u32) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> (64 - count)
    }

    /// A key for the sampler of the protocols.
    pub fn key(&mut self) -> DrawKey {
        let mut bytes = [0; 64];
        bytes.iter_mut().for_each(|byte| *byte = self.bits(8) as u8);
        DrawKey::new(&bytes)
    }
}

/// x mod P.
pub fn fp(x: u64) -> Fp {
    Fp::reduce(x)
}

/// The value at x of the polynomial through these points, by divided differences, as a check on Lagrange weights.
pub fn through<F: Scalar>(points: &[(F, F)], x: F) -> F {
    let mut differences = Vec::from_iter(points.iter().map(|point| point.1));
    for order in 1..points.len() {
        for i in (order..points.len()).rev() {
            differences[i] =
                (differences[i] - differences[i - 1]) * (points[i].0 - points[i - order].0).inv();
        }
    }
    points.iter().zip(differences).rev().fold(F::ZERO, |value, (point, d)| value * (x - point.0) + d)
}

/// The key (s1, s2) of the wide distribution, from its 12,544 signs.
pub fn wide_key(signs: &[i8]) -> Vec<i64> {
    assert_eq!(signs.len(), WIDE_KEY_SIGNS, "the key takes 12,544 signs");
    let (first, second) = signs.split_at(WIDE_S1.len() * LEN_L);
    let half = |weights: &[i64], signs: &[i8], len: usize, i: usize| {
        weights.iter().enumerate().map(|(k, w)| w * signs[len * k + i] as i64).sum::<i64>() / 2
    };
    let s1 = (0..LEN_L).map(|i| half(&WIDE_S1, first, LEN_L, i));
    s1.chain((0..LEN_K).map(|i| half(&WIDE_S2, second, LEN_K, i))).collect()
}

/// A key (s1, s2) of this distribution.
pub fn key(dist: KeyDist, rng: &mut Rng) -> Vec<i64> {
    match dist {
        KeyDist::Fips204 => {
            let mut trit = || loop {
                let x = rng.bits(2) as i64;
                if x < 3 {
                    break x - 1;
                }
            };
            (0..COORDINATES).map(|_| trit() + 3 * trit()).collect()
        }
        KeyDist::Wide => {
            wide_key(&Vec::from_iter((0..WIDE_KEY_SIGNS).map(|_| if rng.bits(1) == 1 { 1 } else { -1 })))
        }
    }
}

/// The product of two polynomials of Z[X]/(X^256 + 1).
pub fn product(a: &[i64], b: &[i64]) -> Vec<i64> {
    let mut out = vec![0; N];
    for (i, &x) in a.iter().enumerate().filter(|(_, x)| **x != 0) {
        for (j, &y) in b.iter().enumerate() {
            if i + j < N { out[i + j] += x * y } else { out[i + j - N] -= x * y }
        }
    }
    out
}

/// The Gram values: coefficients 0 to 127 of the sum over the polynomials s_b of scale_b^2 s_b s_b*.
pub fn gram(s: &[i64], params: &Params) -> Vec<i64> {
    let mut sum = vec![0; N];
    for b in 0..POLYNOMIALS {
        let (poly, scale) = (&s[N * b..N * (b + 1)], params.scale(b));
        product(poly, &ntt::conj(poly)).iter().zip(&mut sum).for_each(|(&x, sum)| *sum += scale * scale * x);
    }
    sum.truncate(N / 2);
    sum
}

/// The key test on the Gram values over the square of the first scale: value 0 and the sum of the squares of the
/// others stay within their caps.
pub fn key_passes(gram: &[i64], params: &Params) -> bool {
    let square = params.scales[0] * params.scales[0];
    assert!(gram.iter().all(|x| x % square == 0), "the second scale is a multiple of the first");
    let squares: i128 = gram[1..].iter().map(|&x| (x / square) as i128 * (x / square) as i128).sum();
    gram[0] / square <= params.caps[0] as i64 && squares <= params.caps[1] as i128
}

/// The NTT mod P of each polynomial of a vector.
pub fn slots(x: &[i64]) -> Vec<Fp> {
    let mut v: Vec<Fp> = x.iter().map(|&x| Fp::small(x)).collect();
    ntt::forward_each(&mut v);
    v
}

/// A key that passes the key test, with its public key.
pub struct Key {
    /// s1 and then s2.
    pub s: Vec<i64>,
    /// The Gram values of s.
    pub gram: Vec<i64>,
    /// The matrix A and the whole of t = A s1 + s2.
    pub public: PublicKey,
    /// The NTT mod P of s.
    pub slots: Vec<Fp>,
}

impl Key {
    /// Draws keys until one passes the key test.
    pub fn new(params: &Params, rng: &mut Rng) -> Self {
        loop {
            let s = key(params.key, rng);
            let gram = gram(&s, params);
            if !key_passes(&gram, params) {
                continue;
            }
            let matrix = Matrix::expand(&core::array::from_fn(|_| rng.bits(8) as u8));
            let s1 = Vec::from_iter(s[..LEN_L].iter().map(|&x| Fq::from_i64(x)));
            let t = matrix.apply(&s1).iter().zip(&s[LEN_L..]).map(|(&a, &b)| a + Fq::from_i64(b)).collect();
            return Self { slots: slots(&s), s, gram, public: PublicKey::new(matrix, t) };
        }
    }
}

/// The nonces of one block of four attempts: the entries under the Hadamard matrix, each coordinate times a sign.
pub fn block(rng: &mut Rng) -> Vec<i64> {
    let mut entry = || {
        let bits = rng.bits((SIGNS + BITS) as u32);
        let bit = |i: usize| (bits >> i & 1) as u8;
        dist::entry(&core::array::from_fn(bit), &core::array::from_fn(|i| bit(SIGNS + i)))
    };
    let mut x = Vec::from_iter((0..BLOCK).map(|_| entry()));
    hadamard::mix(&mut x);
    x.iter().map(|&x| if rng.bits(1) == 1 { x } else { -x }).collect()
}

/// u, the sum over b of scale_b x_b s_b* mod P, by coefficient.
pub fn cross(params: &Params, x: &[i64], s: &[i64]) -> Vec<i64> {
    let (x, s, mut u) = (slots(x), slots(s), vec![Fp::ZERO; N]);
    for b in 0..POLYNOMIALS {
        let scale = Fp::small(params.scale(b));
        u.iter_mut().enumerate().for_each(|(k, u)| *u = *u + scale * x[N * b + k] * s[N * b + N - 1 - k]);
    }
    ntt::inverse(&mut u);
    u.iter().map(|x| x.value() as i64).collect()
}

/// The exponential noise E and the mask r, which is the first of two candidates below P, or None if there is none.
pub fn noise_and_mask(rng: &mut Rng) -> Option<(u64, u64)> {
    let numbers: [u64; NUMBERS] = core::array::from_fn(|_| rng.bits(NUMBER_BITS as u32));
    let low: [u8; NOISE_BITS] = core::array::from_fn(|_| rng.bits(1) as u8);
    let candidates = [rng.bits(CANDIDATE_BITS as u32), rng.bits(CANDIDATE_BITS as u32)];
    candidates.into_iter().find(|&r| r < P).map(|r| (dist::noise(&numbers, &low), r))
}

/// The accept bit: whether the opened value v admits the cell of the mask r.
pub fn accepts(params: &Params, v: Fp, r: u64) -> bool {
    statistic::admitted(params, v)[statistic::cell(r)]
}

/// How an attempt ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// None of the 16 best offsets gave a challenge that passes the filter.
    NoPick,
    /// The rejection test refused, or neither candidate for the mask lay below P.
    Rejected,
    /// The response or the hints did not fit FIPS 204's bounds.
    Unfit,
    /// The signature.
    Signed(Vec<u8>),
}

fn centred(x: i64) -> i64 {
    let x = x.rem_euclid(Q as i64);
    if x > Q as i64 / 2 { x - Q as i64 } else { x }
}

/// lift::round_to_q for a sum of dithers, which may pass that function's range. Whole multiples of P go round it.
fn round_on_sum(x: Fp, dithers: i128) -> Fq {
    lift::round_to_q(x, dithers % P as i128) + Fq::from_i64((dithers / P as i128) as i64)
}

/// count sums of the dithers of this many parties. A few draws stand for each sum: the squares of their weights add up
/// to the number of parties, and the first weight is 1.
pub fn summed(dither: Gaussian, parties: u32, count: usize, rng: &mut Rng) -> Vec<i128> {
    let (key, mut sums) = (rng.key(), vec![0; count]);
    let (mut left, mut weight, mut number) = (parties, 1, 0);
    while left > 0 {
        let drawn = wide(&key, "clear", number, dither, count);
        sums.iter_mut().zip(drawn.iter()).for_each(|(sum, x)| *sum += i128::from(weight) * x);
        left -= weight * weight;
        (weight, number) = (left.isqrt(), number + 1);
    }
    sums
}

/// One attempt on the nonce x, with the summed dithers of this many signers. With test false it skips the rejection
/// test, as a control.
pub fn attempt(
    params: &Params,
    key: &Key,
    table: &OffsetTable,
    mu: &[u8; 64],
    x: &[i64],
    signers: u32,
    test: bool,
    rng: &mut Rng,
) -> Outcome {
    let dithers =
        [summed(params.dithers[0], signers, LEN_L, rng), summed(params.dithers[1], signers, LEN_K, rng)]
            .concat();
    let lifted = |g: usize| round_on_sum(Fp::from_i128(params.lift(g) as i128 * x[g] as i128), dithers[g]);
    let y = Vec::from_iter((0..COORDINATES).map(lifted));
    let ay = key.public.matrix().apply(&y[..LEN_L]);
    let w = Vec::from_iter(ay.iter().zip(&y[LEN_L..]).map(|(&a, &b)| lift::phase(a + b)));
    let Some(pick) = pick::pick(table, params.margin, mu, &w) else { return Outcome::NoPick };
    let Some((e, r)) = noise_and_mask(rng) else { return Outcome::Rejected };
    let v = statistic::plain(&pick.c, &pick.cc, &cross(params, x, &key.s), &key.gram, e, r);
    if test && !accepts(params, v, r) {
        return Outcome::Rejected;
    }
    let cs1 = (0..LEN_L / N).flat_map(|b| product(&pick.c, &key.s[N * b..N * (b + 1)]));
    let terms = cs1.zip(&y).zip(pick.offset());
    let z = Vec::from_iter(terms.map(|((cs, y), offset)| centred(cs + y.value() as i64 + offset)));
    let w1 = Vec::from_iter(pick.w1.iter().map(|&x| x as i64));
    key.public.signature(mu, &pick.ctilde, &z, &w1).map_or(Outcome::Unfit, Outcome::Signed)
}

#[cfg(test)]
mod tests;
