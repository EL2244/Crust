//! A short polynomial from noisy products, by least squares over the reals.
use std::f64::consts::PI;

type Complex = (f64, f64);

/// The values of a polynomial at the 128 roots exp(i pi (2k + 1) / 256) of X^256 + 1 in the upper half plane.
fn values(v: &[f64]) -> Vec<Complex> {
    let at = |k: usize| {
        let term = |j: usize| ((2 * k + 1) * j % 512) as f64 * PI / 256.0;
        (0..256).fold((0.0, 0.0), |(x, y), j| (x + v[j] * term(j).cos(), y + v[j] * term(j).sin()))
    };
    (0..128).map(at).collect()
}

/// The sums of a least-squares fit of several polynomials s from samples y = d s + noise, with one d for all.
pub struct Fit {
    top: Vec<Vec<Complex>>,
    bottom: Vec<f64>,
}

impl Fit {
    /// A fit of count polynomials.
    pub fn new(count: usize) -> Fit {
        Fit { top: vec![vec![(0.0, 0.0); 128]; count], bottom: vec![0.0; 128] }
    }

    /// Adds one sample: d has 256 values, and y has 256 for each polynomial.
    pub fn add(&mut self, d: &[i32], y: &[f64]) {
        let d = values(&d.iter().map(|&x| f64::from(x)).collect::<Vec<f64>>());
        for (top, y) in self.top.iter_mut().zip(y.chunks(256)) {
            for (k, (a, b)) in values(y).into_iter().enumerate() {
                top[k].0 += d[k].0 * a + d[k].1 * b;
                top[k].1 += d[k].0 * b - d[k].1 * a;
            }
        }
        for k in 0..128 {
            self.bottom[k] += d[k].0 * d[k].0 + d[k].1 * d[k].1;
        }
    }

    /// The estimates, as reals.
    pub fn estimate(&self) -> Vec<f64> {
        let one = |top: &Vec<Complex>, j: usize| {
            let term = |k: usize| {
                let angle = ((2 * k + 1) * j % 512) as f64 * PI / 256.0;
                (top[k].0 * angle.cos() + top[k].1 * angle.sin()) / self.bottom[k]
            };
            (0..128).map(term).sum::<f64>() / 128.0
        };
        self.top.iter().flat_map(|top| (0..256).map(move |j| one(top, j))).collect()
    }

    /// The estimates, rounded into [-4, 4], modulo q.
    pub fn rounded(&self) -> Vec<u32> {
        let round = |x: f64| mldsa::ring::from_signed((x.round() as i32).clamp(-4, 4));
        self.estimate().into_iter().map(round).collect()
    }
}
