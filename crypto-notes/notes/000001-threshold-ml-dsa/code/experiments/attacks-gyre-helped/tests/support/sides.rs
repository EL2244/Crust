//! From inequalities on a short polynomial to the polynomial, by approximate message passing.
use gyre_helped::field::centre;
use mldsa::Poly;

/// The inequality <row, s> > threshold if above is set, and < threshold if not. The row has 49 entries of 1 or -1.
#[derive(Clone)]
pub struct Side {
    row: Vec<(usize, f64)>,
    threshold: f64,
    sign: f64,
}

impl Side {
    /// An inequality on coefficient n of c s.
    pub fn new(c: &Poly, n: usize, threshold: f64, above: bool) -> Side {
        let entry = |i: usize| ((n + 256 - i) % 256, centre(c[i]) as f64 * if i > n { -1.0 } else { 1.0 });
        let row = (0..256).filter(|&i| c[i] != 0).map(entry).collect();
        Side { row, threshold, sign: if above { 1.0 } else { -1.0 } }
    }
}

/// The normal density over the normal distribution function at t.
fn ratio(t: f64) -> f64 {
    // Phi(-x) / phi(x) = 1 / (x + 1 / (x + 2 / (x + ...))) for x > 0, and Phi(x) = 1/2 + phi(x) (x + x^3 / 3 + x^5 / (3 5) + ...).
    let (x, density) = (t.abs(), (-t * t / 2.0).exp() / std::f64::consts::TAU.sqrt());
    if x < 3.0 {
        let (mut term, mut series) = (t, t);
        for k in 1..36 {
            term *= t * t / f64::from(2 * k + 1);
            series += term;
        }
        return density / (0.5 + density * series);
    }
    let fraction = (1..=32).rev().fold(x, |below, k| x + f64::from(k) / below);
    if t < 0.0 { fraction } else { density / (1.0 - density / fraction) }
}

/// The likeliest value on [-4, 4] of each coefficient, after 100 damped passes over the inequalities.
pub fn fit(sides: &[Side]) -> Vec<i64> {
    let (mut mean, mut spread, mut best) = ([0.0; 256], [20.0 / 3.0; 256], vec![0; 256]);
    let mut pull = vec![0.0; sides.len()];
    for _ in 0..100 {
        let (mut sum, mut weight) = ([0.0; 256], [1e-9; 256]);
        for (side, pull) in sides.iter().zip(&mut pull) {
            let v = 0.05 + side.row.iter().map(|&(i, _)| spread[i]).sum::<f64>();
            let at = side.row.iter().map(|&(i, a)| a * mean[i]).sum::<f64>() - v * *pull;
            let t = side.sign * (at - side.threshold) / v.sqrt();
            let r = ratio(t);
            *pull = (*pull + side.sign * r / v.sqrt()) / 2.0;
            for &(i, a) in &side.row {
                sum[i] += a * *pull;
                weight[i] += r * (t + r) / v;
            }
        }
        for i in 0..256 {
            let near = mean[i] + sum[i] / weight[i];
            best[i] = near.round().clamp(-4.0, 4.0) as i64;
            let square = |x: f64| (x - near) * (x - near);
            let odds = |x: f64| ((square(best[i] as f64) - square(x)) * weight[i] / 2.0).exp();
            let moment = |e: i32| (-4..=4).map(|x| f64::from(x).powi(e) * odds(x.into())).sum::<f64>();
            let (m1, m2) = (moment(1) / moment(0), moment(2) / moment(0));
            (mean[i], spread[i]) = ((mean[i] + m1) / 2.0, (spread[i] + m2 - m1 * m1) / 2.0);
        }
    }
    best
}
