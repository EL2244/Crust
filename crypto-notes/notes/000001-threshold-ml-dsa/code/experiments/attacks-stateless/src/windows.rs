//! s1 from sets of values that hold the coefficients of c s1, for several challenges c.
//!
//! The solver passes means and variances between the coefficients of s1, which lie in [-4, 4], and those of each
//! product, which lie in their sets (approximate message passing). It is a tool of the attacker and works on floats.
use mldsa::Poly;
use mldsa::ring::{centre, from_signed};

/// What one challenge shows: for each of the 1280 coefficients of c s1 the values that it can have. An empty set
/// says nothing.
pub struct Seen {
    /// The challenge.
    pub c: Poly,
    /// The sets.
    pub allowed: Vec<Vec<i16>>,
}

/// The mean and the variance of a normal law at (mean, var), cut down to some values.
fn cut(values: impl Iterator<Item = f64> + Clone, mean: f64, var: f64) -> (f64, f64) {
    let near = values.clone().map(|v| (v - mean) * (v - mean)).fold(f64::MAX, f64::min);
    let (mut total, mut first, mut second) = (0.0, 0.0, 0.0);
    for v in values {
        let w = ((near - (v - mean) * (v - mean)) / (2.0 * var)).exp();
        (total, first, second) = (total + w, first + w * v, second + w * v * v);
    }
    let m = first / total;
    (m, (second / total - m * m).max(1e-9))
}

/// The terms of coefficient i of c s: the place in s and the sign.
fn terms(c: &Poly, i: usize) -> Vec<(usize, f64)> {
    let signed = |k: usize| f64::from(centre(c[k])) * if k <= i { 1.0 } else { -1.0 };
    (0..256).filter(|&k| c[k] != 0).map(|k| ((256 + i - k) % 256, signed(k))).collect()
}

/// Polynomial p of s1, as far as the sets show it.
pub fn polynomial(seen: &[Seen], p: usize) -> Poly {
    let places = seen.iter().flat_map(|s| (0..256).map(move |i| (s, i)));
    let known = places.filter(|(s, i)| !s.allowed[256 * p + i].is_empty());
    let rows: Vec<_> = known.map(|(s, i)| (terms(&s.c, i), &s.allowed[256 * p + i])).collect();
    let (mut mean, mut var, mut pull) = ([0.0; 256], [20.0 / 3.0; 256], vec![0.0; rows.len()]);
    let mut best = [0; 256];
    for _ in 0..60 {
        let (mut force, mut weight) = ([0.0; 256], [1e-9; 256]);
        for (r, (terms, allowed)) in rows.iter().enumerate() {
            let spread = terms.iter().map(|t| var[t.0]).sum::<f64>().max(1e-3);
            let guess = terms.iter().map(|t| t.1 * mean[t.0]).sum::<f64>() - spread * pull[r];
            let (m, v) = cut(allowed.iter().map(|&a| f64::from(a)), guess, spread);
            pull[r] = 0.3 * pull[r] + 0.7 * (m - guess) / spread;
            for t in terms {
                force[t.0] += t.1 * pull[r];
                weight[t.0] += ((1.0 - v / spread) / spread).max(0.0);
            }
        }
        for j in 0..256 {
            let (m, v) = cut((-4..=4).map(f64::from), mean[j] + force[j] / weight[j], 1.0 / weight[j]);
            (mean[j], var[j]) = (0.3 * mean[j] + 0.7 * m, 0.3 * var[j] + 0.7 * v);
            best[j] = mean[j].round() as i32;
        }
        let value = |terms: &[(usize, f64)]| terms.iter().map(|t| t.1 as i32 * best[t.0]).sum::<i32>() as i16;
        if rows.iter().all(|(terms, allowed)| allowed.contains(&value(terms))) {
            break;
        }
    }
    best.map(from_signed)
}

/// The five polynomials of s1.
pub fn s1(seen: &[Seen]) -> Vec<Poly> {
    std::thread::scope(|scope| {
        let parts: Vec<_> = (0..5).map(|p| scope.spawn(move || polynomial(seen, p))).collect();
        parts.into_iter().map(|t| t.join().expect("a polynomial")).collect()
    })
}
