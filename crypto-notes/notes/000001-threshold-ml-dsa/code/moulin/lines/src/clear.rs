//! The nonce in the clear, over the integers and straight from the definitions, and one attempt to sign with it. Tests
//! compare the maps on shares with it, and measurements of rates run on it. Nothing here is constant-time.
use moulin_core::clear::{Key, Outcome, Rng, accepts, cross, product, summed};
use moulin_core::dist::{CANDIDATE_BITS, NOISE_BITS, NOISE_PERIOD, NUMBER_BITS, NUMBERS, THRESHOLDS};
use moulin_core::field::{Fp, P, Q};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::gauss::widths::honest_majority_share;
use moulin_core::hash::g;
use moulin_core::ntt::N;
use moulin_core::pick::{OffsetTable, pick};
use moulin_core::{lift, statistic};

use crate::paley::Paley;
use crate::profile::{DIVISOR, KINDS, Profile, SHORT};
use crate::signs::{bit, expand};
use crate::suite::Suite;

/// All signs of a block.
pub struct Signs {
    /// The secret signs, 1 or -1, in the order of the layout.
    pub secret: Vec<i8>,
    /// The bits of the public signs.
    pub public: Vec<u8>,
}

impl Signs {
    /// Draws all signs from a seed. A set bit gives -1.
    pub fn draw(profile: &Profile, seed: &[u8; 32]) -> Self {
        let mut bytes = vec![0; profile.signs().div_ceil(8)];
        g("lines/test/secret", &[seed]).fill(&mut bytes);
        let secret = (0..profile.signs()).map(|i| 1 - 2 * bit(&bytes, 0, i) as i8).collect();
        Self { secret, public: expand(profile, &[], seed) }
    }

    /// The secret signs mod P.
    pub fn residues(&self) -> Vec<Fp> {
        self.secret.iter().map(|&s| Fp::from_i64(s as i64)).collect()
    }
}

/// Four times the short factor, and the long factor, of each kept line.
pub fn factors(profile: &Profile, signs: &Signs) -> (Vec<i64>, Vec<i64>) {
    let (q, weights) = (profile.prime, profile.level_weights());
    let (mut short, mut long) = (vec![0; profile.lines()], vec![0; profile.lines()]);
    for (a, i) in (0..profile.directions).flat_map(|a| (0..q * q).map(move |i| (a, i))) {
        let (kind, b, c) = (profile.kind(a, i), i / q, i % q);
        if kind == KINDS {
            continue;
        }
        let term = |k: usize| {
            let public = 1 - 2 * bit(&signs.public, profile.row(a, k, b), c) as i64;
            weights[(KINDS + 1) * k + kind] as i64 * public * signs.secret[profile.meets(a, b, c, k)] as i64
        };
        let l = profile.place(a, i);
        let own = [signs.secret[profile.points() + l], signs.secret[profile.second() + l]];
        short[l] = profile.own_short as i64 * own[0] as i64 + (0..SHORT).map(term).sum::<i64>();
        long[l] = profile.own_long as i64 * own[1] as i64 + (SHORT..profile.levels).map(term).sum::<i64>();
    }
    (short, long)
}

/// The entries, which are integers since four times the short factor and the long factor are both even.
pub fn entries(profile: &Profile, signs: &Signs) -> Vec<i64> {
    let (short, long) = factors(profile, signs);
    let entry = |(s, l): (i64, i64)| {
        assert_eq!(s * l % DIVISOR as i64, 0, "an entry is an integer");
        s * l / DIVISOR as i64
    };
    short.into_iter().zip(long).map(entry).collect()
}

/// The nonces of a block, attempt after attempt. The product mod P is exact, since no value reaches 2^33.
pub fn nonces(profile: &Profile, paley: &Paley, signs: &Signs) -> Vec<i64> {
    let entries = Vec::from_iter(entries(profile, signs).into_iter().map(Fp::from_i64));
    let mixed = paley.apply(&entries);
    signs.secret[profile.outer()..].iter().zip(mixed.iter()).map(|(&s, x)| s as i64 * x.centred()).collect()
}

/// The nonces of a block, from a seed.
pub fn block(profile: &Profile, paley: &Paley, seed: &[u8; 32]) -> Vec<i64> {
    nonces(profile, paley, &Signs::draw(profile, seed))
}

/// The exponential noise E under the thresholds of the suite.
pub fn noise(suite: &Suite, rng: &mut Rng) -> u64 {
    let numbers: [u64; NUMBERS] = core::array::from_fn(|_| rng.bits(NUMBER_BITS as u32));
    let digits =
        THRESHOLDS.iter().zip(suite.thresholds).map(|(&(i, _, e), below)| u64::from(numbers[i] < below) << e);
    digits.sum::<u64>() + (0..NOISE_BITS / NOISE_PERIOD).map(|_| rng.bits(NOISE_PERIOD as u32)).sum::<u64>()
}

/// The summed dithers of the 2f + 1 parties that round, for each coordinate of a nonce.
fn dithers(suite: &Suite, f: usize, rng: &mut Rng) -> Vec<i128> {
    let share = |part: usize| honest_majority_share(suite.params.dithers[part], f);
    [summed(share(0), 2 * f as u32 + 1, LEN_L, rng), summed(share(1), 2 * f as u32 + 1, LEN_K, rng)].concat()
}

/// One attempt on the nonce x, with the summed dithers of the 2f + 1 parties that round. With test false it skips the
/// rejection test, as a control.
pub fn attempt(
    suite: &Suite,
    key: &Key,
    table: &OffsetTable,
    mu: &[u8; 64],
    x: &[i64],
    f: usize,
    test: bool,
    rng: &mut Rng,
) -> Outcome {
    let (params, dithers) = (&suite.params, dithers(suite, f, rng));
    let lifted = |(g, &x): (usize, &i64)| {
        lift::round_to_q(Fp::from_i128(params.lift(g) as i128 * x as i128), dithers[g])
    };
    let y = Vec::from_iter(x.iter().enumerate().map(lifted));
    let ay = key.public.matrix().apply(&y[..LEN_L]);
    let w = Vec::from_iter(ay.iter().zip(&y[LEN_L..]).map(|(&a, &b)| lift::phase(a + b)));
    let Some(pick) = pick(table, params.margin, mu, &w) else { return Outcome::NoPick };
    let candidates = [rng.bits(CANDIDATE_BITS as u32), rng.bits(CANDIDATE_BITS as u32)];
    let Some(r) = candidates.into_iter().find(|&r| r < P) else { return Outcome::Rejected };
    let v = statistic::plain(&pick.c, &pick.cc, &cross(params, x, &key.s), &key.gram, noise(suite, rng), r);
    if test && !accepts(params, v, r) {
        return Outcome::Rejected;
    }
    let cs1 = (0..LEN_L / N).flat_map(|b| product(&pick.c, &key.s[N * b..N * (b + 1)]));
    let centred = |x: i64| (x + Q as i64 / 2).rem_euclid(Q as i64) - Q as i64 / 2;
    let terms = cs1.zip(&y).zip(pick.offset());
    let z = Vec::from_iter(terms.map(|((cs, y), offset)| centred(cs + y.value() as i64 + offset)));
    let w1 = Vec::from_iter(pick.w1.iter().map(|&x| x as i64));
    key.public.signature(mu, &pick.ctilde, &z, &w1).map_or(Outcome::Unfit, Outcome::Signed)
}

#[cfg(test)]
mod tests;
