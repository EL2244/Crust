//! One short ring element s from many facts on coefficients of products c s, by approximate message passing.
use mldsa::ring::intt;
use mldsa::{Poly, Q};

/// A challenge as its 49 places and signs.
#[derive(Clone, Copy)]
pub struct Sparse {
    places: [u8; 49],
    minus: u64,
}

impl Sparse {
    /// From the transform of a challenge.
    pub fn of(transform: &Poly) -> Sparse {
        let mut c = *transform;
        intt(&mut c);
        let mut places = (0..256).filter(|&i| c[i] != 0);
        let places = std::array::from_fn(|_| places.next().unwrap() as u8);
        let minus = (0..49).map(|k| ((c[places[k] as usize] == Q - 1) as u64) << k).sum();
        Sparse { places, minus }
    }

    /// The places and signs of the coefficients of s whose sum is coefficient j of c s.
    pub fn row(&self, j: usize) -> impl Iterator<Item = (usize, i32)> + '_ {
        (0..49).map(move |k| {
            let (p, negative) = (self.places[k] as usize, self.minus >> k & 1 == 1);
            ((j + 256 - p) % 256, if negative == (p > j) { 1 } else { -1 })
        })
    }
}

/// A fact on coefficient j of c s.
pub trait Fact {
    /// The challenge and the coefficient.
    fn at(&self) -> (&Sparse, usize);
    /// How likely the fact is if the coefficient has this value, up to a factor.
    fn weight(&self, value: i32) -> f64;
}

/// Coefficient j of c times an element of (s1, s2) is at least the edge, or below it.
#[derive(Clone, Copy)]
pub struct Bound {
    /// The challenge.
    pub c: Sparse,
    /// The element, from 0 to 4 in s1 and from 5 to 10 in s2.
    pub element: u8,
    /// The coefficient.
    pub j: u8,
    /// The edge.
    pub edge: i32,
    /// Whether the value is at least the edge.
    pub above: bool,
}

impl Bound {
    /// Whether the bound excludes the value 0, so that it goes against the likelier guess.
    pub fn crossed(&self) -> bool {
        self.above != (self.edge <= 0)
    }
}

impl Fact for Bound {
    fn at(&self) -> (&Sparse, usize) {
        (&self.c, self.j as usize)
    }

    fn weight(&self, value: i32) -> f64 {
        if (value >= self.edge) == self.above { 1.0 } else { 1e-9 }
    }
}

/// e^x for x <= 0, from sums and products alone, so that all machines agree.
fn exp(x: f64) -> f64 {
    let small = x.max(-700.0) / 1024.0;
    let series = (1..12).rev().fold(1.0, |sum, k| 1.0 + sum * small / k as f64);
    (0..10).fold(series, |y, _| y * y)
}

/// The mean and the variance of an integer from low to high with weight(v) exp(-(v - mean)^2 / (2 variance)), and the
/// same with no weight.
fn moments(low: i32, high: i32, mean: f64, variance: f64, weight: impl Fn(i32) -> f64) -> [(f64, f64); 2] {
    let gap = low as f64 - mean;
    let near = (mean.round().clamp(low as f64, high as f64) - mean).powi(2);
    let (step, slope) = (exp(-1.0 / variance), (2.0 * gap + 1.0) / (2.0 * variance));
    let mut bell = exp((near - gap * gap) / (2.0 * variance));
    let mut ratio = if slope > 0.0 { exp(-slope) } else { 1.0 / exp(slope) };
    let mut sums = [[0.0; 3]; 2];
    for v in low..=high {
        let x = v as f64 - mean;
        for (sum, w) in sums.iter_mut().zip([bell * weight(v), bell]) {
            *sum = [sum[0] + w, sum[1] + w * x, sum[2] + w * x * x];
        }
        (bell, ratio) = (bell * ratio, ratio * step);
    }
    sums.map(|[a, b, c]| (mean + b / a, c / a - b * b / (a * a)))
}

/// The element with coefficients uniform on [-4, 4] that the facts suggest.
///
/// It keeps a mean and a variance for each coefficient of s. In a round, each fact reads its product as normal under
/// these beliefs, less its own last pull. The pull is the move of the mean that the fact causes, over the variance. Each
/// coefficient then sums the pulls and the gains in precision of its facts, and weighs its nine values anew. Updates are
/// halved, and variances are kept from extremes, so that the rounds settle.
pub fn solve<F: Fact>(facts: &[F]) -> [i32; 256] {
    let (mut mean, mut variance, mut pull) = ([0.0; 256], [20.0 / 3.0; 256], vec![0.0; facts.len()]);
    for _ in 0..150 {
        let (mut push, mut precision) = ([0.0; 256], [1e-6; 256]);
        for (fact, pull) in facts.iter().zip(&mut pull) {
            let (c, j) = fact.at();
            let (m, v) =
                c.row(j).fold((0.0, 0.0), |x, (i, sign)| (x.0 + sign as f64 * mean[i], x.1 + variance[i]));
            let v = f64::max(v, 0.25);
            let (m, reach) = (m - v * *pull, 5.0 * v.sqrt() + 1.0);
            let (low, high) = ((m - reach).floor() as i32, (m + reach).ceil() as i32);
            let [with, without] = moments(low, high, m, v, |value| fact.weight(value));
            *pull = (*pull + (with.0 - without.0) / v) / 2.0;
            for (i, sign) in c.row(j) {
                push[i] += sign as f64 * *pull;
                precision[i] += (without.1 - with.1) / (v * v);
            }
        }
        for i in 0..256 {
            let spread = 1.0 / precision[i].clamp(1e-6, 20.0);
            let seen = (mean[i] + push[i] / precision[i].max(1e-6)).clamp(-6.0, 6.0);
            let next = moments(-4, 4, seen, spread, |_| 1.0)[0];
            (mean[i], variance[i]) = ((mean[i] + next.0) / 2.0, (variance[i] + next.1) / 2.0);
        }
        if variance.iter().all(|&v| v < 1e-3) {
            break;
        }
    }
    mean.map(|m| m.round() as i32)
}
