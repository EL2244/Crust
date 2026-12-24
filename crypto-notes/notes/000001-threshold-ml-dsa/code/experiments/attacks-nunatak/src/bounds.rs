//! Bounds on c s1 and c s2 from releases of attempts that the true test would refuse, and a polynomial of the key
//! from such bounds. The key is the vector s = (s2, s1) of eleven polynomials.
use crate::insider::{Attempt, Challenged, Insider, Released};
use crate::ring::{matrix_times, minus, plus, times};
use mldsa::ring::centre;
use mldsa::{Poly, Q};
use nunatak::params::G;

/// A bound sign * (c s)[place] >= least.
#[derive(Clone)]
pub struct Bound {
    /// The challenge.
    pub c: Poly,
    /// The place, below 1536 for s2.
    pub place: usize,
    /// 1 for a lower bound and -1 for an upper one.
    pub sign: i32,
    /// The least value of the left side.
    pub least: i32,
}

impl Bound {
    /// The coefficients of one polynomial of s that the left side adds, each with its sign.
    fn row(&self) -> Vec<(usize, f64)> {
        let j = self.place % 256;
        let term =
            |e: usize| ((j + 256 - e) % 256, self.sign * centre(self.c[e]) * if e <= j { 1 } else { -1 });
        (0..256).filter(|&e| self.c[e] != 0).map(term).map(|(i, x)| (i, f64::from(x))).collect()
    }

    /// Whether a vector s meets the bound.
    pub fn holds(&self, s: &[u32]) -> bool {
        let from = self.place / 256 * 256;
        self.row().iter().map(|&(i, x)| x * f64::from(centre(s[from + i]))).sum::<f64>()
            >= f64::from(self.least)
    }
}

/// The start a0 of Lemma 1 of the proof at each place: the lifted sum of three pieces lies in [a0, a0 + q), and two
/// known pieces x and y fix a0. The precision is 16 bits for xi and 14 for xi'.
pub fn starts(x: &[u32], y: &[u32], bits: u32) -> Vec<i64> {
    let (q, cells) = (i64::from(Q), 1i64 << bits);
    let one = |(&x, &y): (&u32, &u32)| {
        let (x, y) = (i64::from(x), i64::from(y));
        let known = x * cells / q + y * cells / q + 1;
        ((cells - known % cells) * q + cells - 1) / cells - q + x + y - q * (known / cells)
    };
    x.iter().zip(y).map(one).collect()
}

/// The bounds within reach of zero that a release shows, from the true sums psi and psi' modulo q. The dithers and g
/// give the integer N + 8 c s1 behind psi, and so z. Then A z - c t gives the integer N' - 16 c s2 behind psi'. N and
/// N' lie in [a0, a0 + q).
pub fn shown(
    e1: &Insider,
    attempt: &Attempt,
    at: &Challenged,
    release: &Released,
    sums: (&[u32], &[u32]),
    reach: i64,
) -> Vec<Bound> {
    let ([own, common], q, mut out) = (&attempt.pieces, i64::from(Q), Vec::new());
    // a0 <= whole + step * sign * (c s)[place] < a0 + q
    let mut add = |place: usize, a0: i64, whole: i64, step: i64, sign: i32| {
        let (lower, upper) =
            ((a0 - whole + step - 1).div_euclid(step), (a0 + q - 1 - whole).div_euclid(step));
        for (sign, least) in [(sign, lower), (-sign, -upper)] {
            if least.abs() <= reach {
                out.push(Bound { c: at.c, place, sign, least: least as i32 });
            }
        }
    };
    let lifts = |x: u32| [0, -q, q].map(|k| i64::from(x) + k).into_iter();
    for (i, a0) in starts(&own.xi, &common.xi, 16).into_iter().enumerate() {
        let rest =
            i64::from(attempt.rounding[i]) - i64::from(own.dither[i] + common.dither[i] + release.dither[i]);
        add(1536 + i, a0, lifts(sums.0[i]).find(|x| (x + rest) % 8 == 0).expect("a lift"), 8, -1);
    }
    let z = attempt.response(sums.0, release).expect("a true response");
    let r = minus(&matrix_times(&e1.public.a, &z), &times(&at.c, &e1.t));
    for (i, a0) in starts(&own.xi2, &common.xi2, 14).into_iter().enumerate() {
        let near = 16 * i64::from(r[i]) + 8 * i64::from(G) - q * i64::from(at.w1[i]);
        add(
            i,
            a0,
            lifts(sums.1[i]).find(|x| (x - near + 432).rem_euclid(16 * q) <= 861).expect("a lift"),
            16,
            1,
        );
    }
    out
}

/// The sum of three vectors.
pub fn sum(a: &[u32], b: &[u32], c: &[u32]) -> Vec<u32> {
    plus(&plus(a, b), c)
}

/// The normal density at a over the normal mass below a.
fn ratio(a: f64) -> f64 {
    // Phi(-x) / phi(x) = 1 / (x + 1 / (x + 2 / (x + ...))) for x > 0, and Phi(x) = 1/2 + phi(x) (x + x^3 / 3 + x^5 / (3 5) + ...).
    let (x, density) = (a.abs(), (-a * a / 2.0).exp() / std::f64::consts::TAU.sqrt());
    if x < 3.0 {
        let (mut term, mut series) = (a, a);
        for k in 1..36 {
            term *= a * a / f64::from(2 * k + 1);
            series += term;
        }
        return density / (0.5 + density * series);
    }
    let fraction = (1..=32).rev().fold(x, |below, k| x + f64::from(k) / below);
    if a < 0.0 { fraction } else { density / (1.0 - density / fraction) }
}

/// A polynomial with values in [-4, 4] that meets all bounds on it, by approximate message passing, or None.
pub fn polynomial(bounds: &[&Bound]) -> Option<Vec<u32>> {
    let rows: Vec<Vec<(usize, f64)>> = bounds.iter().map(|b| b.row()).collect();
    let (mut mean, mut spread, mut pull) = ([0.0; 256], [20.0 / 3.0; 256], vec![0.0; rows.len()]);
    for round in 0..300 {
        let (mut weight, mut push) = ([1e-12; 256], [0.0; 256]);
        for (r, row) in rows.iter().enumerate() {
            let v = row.iter().map(|&(i, _)| spread[i]).sum::<f64>() + 1e-3;
            let p = row.iter().map(|&(i, x)| x * mean[i]).sum::<f64>() - v * pull[r];
            let a = (p - f64::from(bounds[r].least) + 0.5) / v.sqrt();
            let l = ratio(a);
            pull[r] = if round == 0 { l / v.sqrt() } else { (pull[r] + l / v.sqrt()) / 2.0 };
            for &(i, x) in row {
                weight[i] += l * (l + a) / v;
                push[i] += x * pull[r];
            }
        }
        for i in 0..256 {
            let at = mean[i] + push[i] / weight[i];
            let log = |s: i32| -(f64::from(s) - at).powi(2) * weight[i] / 2.0;
            let top = (-4..=4).map(log).fold(f64::MIN, f64::max);
            let moment = |k: i32| (-4..=4).map(|s| f64::from(s).powi(k) * (log(s) - top).exp()).sum::<f64>();
            let m = moment(1) / moment(0);
            spread[i] = (spread[i] + moment(2) / moment(0) - m * m) / 2.0;
            mean[i] = (mean[i] + m) / 2.0;
        }
        let meets = |(row, b): (&Vec<(usize, f64)>, &&Bound)| {
            row.iter().map(|&(i, x)| x * mean[i].round()).sum::<f64>() >= f64::from(b.least)
        };
        if rows.iter().zip(bounds).all(meets) {
            return Some(mean.iter().map(|m| mldsa::ring::from_signed(m.round() as i32)).collect());
        }
    }
    None
}
