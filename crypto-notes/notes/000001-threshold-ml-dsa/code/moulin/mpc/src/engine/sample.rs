//! The engine's samplers. A vector has a name and a number k of its own. A Gaussian vector reads the four
//! streams 4k to 4k + 3 of its name, value i from stream 4k + (i mod 4). A uniform vector reads stream 4k, by
//! rejection.
use moulin_core::gauss::scan::{BIAS, Scan, SmallScan};
use moulin_core::gauss::tables;

use super::params::{Chain, Interval};
use crate::field::Fp;
use crate::hash::{Four, Stream, g_under};
use crate::labels;
use crate::ring::{FIELD, I192, Modulus, PRIMES, Prime, Residues, TRIES, product};
use crate::secret::Secret;

/// A party's secret key of draws for one step.
pub struct Draws(Secret<Vec<u8>>);

impl Draws {
    /// The key, from the next 64 bytes of a secret stream.
    pub fn fresh(mut fresh: Stream) -> Self {
        let mut key = Secret::new(vec![0; 64]);
        fresh.fill(&mut key);
        Self(key)
    }

    /// The stream of a name and an index. Each name and index serves one draw of a step; the callers keep them
    /// distinct.
    pub(crate) fn stream(&self, name: &str, index: u16) -> Stream {
        g_under(&self.0, labels::DRAW, &[name.as_bytes(), &index.to_le_bytes()])
    }

    fn first(&self, name: &str, number: usize) -> Stream {
        assert!(number < 1 << 14, "a vector's number lies below 2^14");
        self.stream(name, 4 * number as u16)
    }

    fn four(&self, name: &str, number: usize) -> Four {
        let k = 4 * number as u16;
        Four::new([
            self.first(name, number),
            self.stream(name, k + 1),
            self.stream(name, k + 2),
            self.stream(name, k + 3),
        ])
    }
}

/// Integers in one word.
pub type Short = Secret<Vec<i64>>;
/// Integers in two words.
pub type Long = Secret<Vec<i128>>;
/// Integers in three words.
pub type Big = Secret<Vec<I192>>;

/// The weights a_1 to a_51: 1, 6, and then each 7 times the last less the one before.
const WEIGHTS: [I192; 51] = weights();

const fn weights() -> [I192; 51] {
    let (mut weights, mut i) = ([I192::ONE; 51], 1);
    while i < 51 {
        weights[i] = weights[i - 1].mul_u64(7).sub(if i == 1 { I192::ONE } else { weights[i - 2] });
        i += 1;
    }
    weights
}

impl Chain {
    /// The chain with no extra weight.
    pub const fn plain(draws: usize) -> Self {
        Self { draws, extra: I192::ZERO }
    }

    /// The extra weight is k times the last one.
    pub const fn times(draws: usize, k: u64) -> Self {
        Self { draws, extra: WEIGHTS[draws - 1].mul_u64(k) }
    }

    const fn sum(self) -> I192 {
        let (mut sum, mut i) = (self.extra, 0);
        while i < self.draws {
            sum = sum.add(WEIGHTS[i]);
            i += 1;
        }
        sum
    }

    /// The largest size of a value.
    pub const fn top(self) -> I192 {
        self.sum().mul_u64(tables::WIDE.len() as u64)
    }

    /// What the bias of all draws adds to a value.
    fn bias(self) -> I192 {
        self.sum().mul_u64(BIAS)
    }

    /// Each weight in pieces of 32 bits, in the order of the draws.
    fn pieces<const L: usize>(self) -> Vec<[u64; L]> {
        let (count, mut out) = (self.draws + (self.extra.bits() > 0) as usize, Vec::new());
        for k in 0..count {
            let (weight, mut pieces) = (if k < self.draws { WEIGHTS[k] } else { self.extra }, [0; L]);
            assert!(weight.bits() as usize <= 32 * L, "the pieces hold each weight");
            for l in 0..L {
                pieces[l] = weight.shr(32 * l as u32).0[0] & 0xffff_ffff;
            }
            out.push(pieces);
        }
        out
    }
}

/// Values of a chain as L sums each, below 2^47. Sum l adds each biased draw times piece l of its weight, so
/// the value is the sum of 2^(32 l) times sum l, less the bias.
fn sums<const L: usize>(
    draws: &Draws,
    name: &str,
    number: usize,
    chain: Chain,
    count: usize,
) -> Secret<Vec<u64>> {
    let (mut scan, pieces) = (Scan::new(draws.four(name, number)), chain.pieces::<L>());
    let mut out = Secret::new(vec![0; L * ((count + 3) / 4 * 4)]);
    for first in 0..(count + 3) / 4 {
        let mut sums = [[0u64; 4]; L];
        for k in 0..pieces.len() {
            let drawn = scan.next();
            for l in 0..L {
                for j in 0..4 {
                    sums[l][j] =
                        sums[l][j].wrapping_add((drawn[j] & 511).wrapping_mul(pieces[k][l] & 0xffff_ffff));
                }
            }
        }
        for j in 0..4 {
            for l in 0..L {
                out[L * (4 * first + j) + l] = sums[l][j];
            }
        }
    }
    out
}

/// Values of the Gaussian of width 4.2, for a count that is a multiple of 4.
pub fn small(draws: &Draws, name: &str, number: usize, count: usize) -> Short {
    assert!(count / 4 * 4 == count, "whole groups of four");
    let (mut scan, mut out) = (SmallScan::new(draws.four(name, number)), Secret::new(vec![0; count]));
    for first in 0..count / 4 {
        let drawn = scan.next();
        for j in 0..4 {
            out[4 * first + j] = drawn[j].wrapping_sub(BIAS) as i64;
        }
    }
    out
}

/// Values of a chain in one word.
pub fn narrow(draws: &Draws, name: &str, number: usize, chain: Chain, count: usize) -> Short {
    assert!(chain.top().bits() <= 62, "the values fit one word");
    let (sums, bias) = (sums::<2>(draws, name, number, chain, count), chain.bias().0[0]);
    let mut out = Secret::new(vec![0; count]);
    for i in 0..count {
        out[i] = sums[2 * i].wrapping_add(sums[2 * i + 1] << 32).wrapping_sub(bias) as i64;
    }
    out
}

/// Values of a chain in three words.
pub fn big(draws: &Draws, name: &str, number: usize, chain: Chain, count: usize) -> Big {
    let (sums, mut out) =
        (sums::<5>(draws, name, number, chain, count), Secret::new(vec![chain.bias().negate(); count]));
    for i in 0..count {
        for l in 0..5 {
            out[i] = out[i].add(I192([sums[5 * i + l], 0, 0]).shl(32 * l as u32));
        }
    }
    out
}

/// Values of a chain in two words.
pub fn wide(draws: &Draws, name: &str, number: usize, chain: Chain, count: usize) -> Long {
    assert!(chain.top().bits() <= 126, "the values fit two words");
    let (values, mut out) = (big(draws, name, number, chain, count), Secret::new(vec![0; count]));
    for i in 0..count {
        out[i] = values[i].low_i128();
    }
    out
}

/// Writes the values that four sums each give, mod a prime.
fn reduce(prime: Prime, sums: &[u64], bias: I192, out: &mut [u64]) {
    let (mut factors, bias) = ([0; 4], prime.grow(prime.of_big(bias)) as i128);
    for l in 0..4 {
        factors[l] = prime.grow(prime.of_big(I192::pow2(32 * l as u32)));
    }
    for i in 0..out.len() {
        let mut x = -bias;
        for l in 0..4 {
            x = x.wrapping_add(product(sums[4 * i + l] as i64, factors[l]));
        }
        out[i] = prime.shrink(x);
    }
}

/// Values of a chain mod Q1 and mod P.
pub fn residues_of(
    draws: &Draws,
    name: &str,
    number: usize,
    chain: Chain,
    count: usize,
) -> (Residues, Secret<Vec<u64>>) {
    let sums = sums::<4>(draws, name, number, chain, count);
    let (mut mod_q, mut mod_p) = (Residues::zero(Modulus::Q1, count), Secret::new(vec![0; count]));
    for g in 0..4 {
        reduce(PRIMES[g], &sums, chain.bias(), mod_q.row_mut(g));
    }
    reduce(FIELD, &sums, chain.bias(), &mut mod_p);
    (mod_q, mod_p)
}

/// The number that the first bytes give, low end first, under a mask.
fn masked(bytes: &[u8; 24], length: usize, mask: I192) -> I192 {
    let mut words = [0u64; 3];
    for b in 0..length {
        words[b / 8] |= (bytes[b] as u64) << (8 * (b % 8)) & mask.0[b / 8];
    }
    I192(words)
}

/// Interval masks, uniform on [-size, size).
pub fn interval(draws: &Draws, name: &str, number: usize, interval: Interval, count: usize) -> Big {
    let (mut stream, range) = (draws.first(name, number), interval.size.shl(1));
    let (length, mask) = ((range.bits() as usize + 7) / 8, I192::pow2(range.bits()).sub(I192::ONE));
    let (mut bytes, mut out) = (Secret::new([0u8; 24]), Secret::new(Vec::with_capacity(count)));
    let mut room = TRIES;
    while out.len() < count {
        stream.fill(&mut bytes[..length]);
        let x = masked(&bytes, length, mask);
        let kept = ct::open(x.less(range)) != 0;
        room -= 1;
        if kept || room == 0 {
            out.push(if kept { x.sub(interval.size) } else { I192::ZERO });
            room = TRIES;
        }
    }
    out
}

impl Interval {
    /// All ones if x lies outside the inner range [-size + margin, size - margin), and else 0.
    pub fn outside(self, x: I192) -> u64 {
        let inner = self.size.sub(self.margin);
        x.less(inner.negate()) | !x.less(inner)
    }
}

/// Uniform values mod P.
pub fn uniform(draws: &Draws, name: &str, number: usize, count: usize) -> Secret<Vec<Fp>> {
    let (mut stream, mut out) = (draws.first(name, number), Secret::new(Vec::with_capacity(count)));
    for _ in 0..count {
        out.push(Fp::reduce(FIELD.draw(&mut stream)));
    }
    out
}

/// Uniform values mod a modulus, prime after prime.
pub fn residues(draws: &Draws, name: &str, number: usize, modulus: Modulus, count: usize) -> Residues {
    let (mut stream, mut out) = (draws.first(name, number), Residues::zero(modulus, count));
    for g in modulus.first()..modulus.end() {
        let row = out.row_mut(g);
        for i in 0..count {
            row[i] = PRIMES[g].draw(&mut stream);
        }
    }
    out
}

/// The integer nearest to x that is y mod P.
pub fn near(x: I192, y: Fp) -> I192 {
    x.add(I192::from_i64(FIELD.centre(FIELD.sub(y.value(), FIELD.of_big(x)))))
}
