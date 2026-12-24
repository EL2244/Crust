//! Discrete Gaussians for dithers and wide masks, in constant time. A wide Gaussian is a weighted sum of draws from one
//! table, by convolution. Each vector reads four streams of its own, and value i reads stream i mod 4.
use self::key::DrawKey;
use self::scan::{BIAS, Scan};
use self::widths::Gaussian;
use crate::hash::{Four, Stream};
use crate::secret::Secret;

pub mod key;
pub mod scan;
pub mod tables;
#[cfg(test)]
mod tests;
pub mod widths;

/// Integers that fit one word.
pub type Short = Secret<Vec<i64>>;
/// Integers in two words.
pub type Long = Secret<Vec<i128>>;

/// The weights 1, 6, 41 and on, each 7 times the last less the one before. The steps are small enough that each
/// partial sum smooths the next.
pub const WEIGHTS: [u64; 20] = chain();

const fn chain() -> [u64; 20] {
    let (mut weights, mut i) = ([1; 20], 1);
    while i < 20 {
        weights[i] = 7 * weights[i - 1] - if i == 1 { 1 } else { weights[i - 2] };
        i += 1;
    }
    weights
}

impl Gaussian {
    /// The Gaussian on the first weights of the chain.
    pub const fn levels(draws: usize) -> Self {
        Self { draws, extra: 0 }
    }

    /// The same with one more draw at a weight of its own.
    pub const fn plus(draws: usize, weight: u64) -> Self {
        Self { draws, extra: weight }
    }

    /// The weights, in the order in which the draws are read.
    pub fn weights(self) -> Vec<u64> {
        let mut weights = WEIGHTS[..self.draws].to_vec();
        if self.extra != 0 {
            weights.push(self.extra);
        }
        weights
    }

    /// The sum of the weights.
    fn sum(self) -> u64 {
        let (weights, mut sum) = (self.weights(), 0);
        for i in 0..weights.len() {
            sum += weights[i];
        }
        sum
    }

    /// The largest size of a value.
    pub fn top(self) -> u64 {
        self.sum() * tables::WIDE.len() as u64
    }
}

/// Stream j of a vector of samples.
pub fn stream(draws: &DrawKey, name: &str, number: usize, j: usize) -> Stream {
    assert!(number < 1 << 14, "a vector's number lies below 16,384");
    draws.stream(name, (4 * number + j) as u16)
}

/// The next value of each stream, as two sums of draws times 32-bit limbs of the weights. Each sum stays below 2^47,
/// so four such products fit one vector step.
#[inline(always)]
fn limbs(scan: &mut Scan, weights: &[u64]) -> [[u64; 4]; 2] {
    let (mut low, mut high) = ([0; 4], [0; 4]);
    for k in 0..weights.len() {
        let drawn = scan.next();
        low = plus(low, drawn, weights[k] as u32);
        high = plus(high, drawn, (weights[k] >> 32) as u32);
    }
    [low, high]
}

/// The wrapping forms keep overflow checks, which would branch on draws, out of the loop.
#[inline(always)]
fn plus(sums: [u64; 4], drawn: [u64; 4], limb: u32) -> [u64; 4] {
    let limb = limb as u64;
    [
        sums[0].wrapping_add(drawn[0].wrapping_mul(limb)),
        sums[1].wrapping_add(drawn[1].wrapping_mul(limb)),
        sums[2].wrapping_add(drawn[2].wrapping_mul(limb)),
        sums[3].wrapping_add(drawn[3].wrapping_mul(limb)),
    ]
}

/// count values of a Gaussian whose top fits one word, from four unread streams. Value i reads stream i mod 4.
pub fn sample(streams: [Stream; 4], gaussian: Gaussian, count: usize) -> Short {
    assert!(gaussian.top() < 1 << 62, "the top fits one word");
    let (mut scan, weights, bias) =
        (Scan::new(Four::new(streams)), gaussian.weights(), gaussian.sum() * BIAS);
    let (mut values, mut first) = (Secret::new(Vec::with_capacity(count)), 0);
    while first < count {
        let sums = limbs(&mut scan, &weights);
        let now = 4.min(count - first);
        for j in 0..now {
            values.push(sums[0][j].wrapping_add(sums[1][j] << 32).wrapping_sub(bias) as i64);
        }
        first += now;
    }
    values
}

/// Values of a Gaussian in two words, from a draw key.
pub fn wide(draws: &DrawKey, name: &str, number: usize, gaussian: Gaussian, count: usize) -> Long {
    let streams = [
        stream(draws, name, number, 0),
        stream(draws, name, number, 1),
        stream(draws, name, number, 2),
        stream(draws, name, number, 3),
    ];
    let (short, mut values) = (sample(streams, gaussian, count), Secret::new(Vec::with_capacity(count)));
    for i in 0..short.len() {
        values.push(short[i] as i128);
    }
    values
}

/// The same draws on chosen bytes, for tests.
#[cfg(any(test, feature = "testing"))]
pub mod given {
    use super::*;

    /// Values on chosen streams.
    pub fn gaussian(streams: [&[u8]; 4], gaussian: Gaussian, count: usize) -> Vec<i64> {
        sample(streams.map(|bytes| Stream::given(bytes.to_vec())), gaussian, count).to_vec()
    }

    /// Uniform values mod P or q on chosen bytes.
    pub fn modulo(bytes: &[u8], prime: u64, count: usize) -> Vec<u64> {
        let mut stream = Stream::given(bytes.to_vec());
        match prime {
            crate::field::P => stream.values::<crate::field::Fp>(count).iter().map(|x| x.value()).collect(),
            _ => stream.values::<crate::field::Fq>(count).iter().map(|x| x.value().into()).collect(),
        }
    }
}
