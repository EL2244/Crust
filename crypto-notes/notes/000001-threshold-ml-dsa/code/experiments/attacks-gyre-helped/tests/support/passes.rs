//! The solver of gyre-helped's test other_helpers.rs: from several u_i = m'_i + c_i w with m'_i on [-9, 8] to w.
use gyre_helped::field::{centre, of_signed, sub};
use mldsa::ring::{Poly, intt, ntt, product, sub_product};
use num_bigint::BigInt;
use std::ops::{AddAssign, Mul, SubAssign};

/// What a pass shows: the transforms of c and of the six rows of u.
pub struct Pass {
    pub c: Poly,
    pub shown: [Poly; 6],
}

/// The centred coefficients of a transform.
fn coefficients(mut hat: Poly) -> Vec<i64> {
    intt(&mut hat);
    hat.iter().map(|&v| centre(v)).collect()
}

/// Whether w explains row r of a pass: what is left lies in the range of m'.
fn explains(w: &Poly, pass: &Pass, r: usize) -> bool {
    let mut left = pass.shown[r];
    sub_product(&mut left, &pass.c, w);
    coefficients(left).iter().all(|v| (-9..=8).contains(v))
}

/// The product modulo X^n + 1, over integers, large integers or reals.
fn times<T: Clone + Default + PartialEq + AddAssign + SubAssign>(a: &[T], b: &[T]) -> Vec<T>
where
    for<'x> &'x T: Mul<&'x T, Output = T>,
{
    let (n, zero) = (a.len(), T::default());
    let mut out = vec![zero.clone(); n];
    for i in (0..n).filter(|&i| a[i] != zero) {
        for j in 0..n {
            if i + j < n { out[i + j] += &a[i] * &b[j] } else { out[i + j - n] -= &a[i] * &b[j] }
        }
    }
    out
}

/// Large F and G with f G - g F = 1, by descent through the norms f(X) f(-X), or None if the last norms share a factor.
fn bezout(f: &[BigInt], g: &[BigInt]) -> Option<[Vec<BigInt>; 2]> {
    if f.len() == 1 {
        let (one, zero) = (BigInt::from(1), BigInt::ZERO);
        let (mut a, mut b) = ([f[0].clone(), one.clone(), zero.clone()], [g[0].clone(), zero, one.clone()]);
        while b[0] != BigInt::ZERO {
            let k = &a[0] / &b[0];
            let next = std::array::from_fn(|i| &a[i] - &k * &b[i]);
            a = std::mem::replace(&mut b, next);
        }
        return (a[0] == one).then(|| [vec![-&a[2]], vec![a[1].clone()]]);
    }
    let flip = |a: &[BigInt]| -> Vec<BigInt> {
        (0..a.len()).map(|j| if j % 2 == 0 { a[j].clone() } else { -&a[j] }).collect()
    };
    let norm = |a: &[BigInt]| -> Vec<BigInt> { times(a, &flip(a)).into_iter().step_by(2).collect() };
    let lift = |a: &[BigInt]| -> Vec<BigInt> { a.iter().flat_map(|v| [v.clone(), BigInt::ZERO]).collect() };
    let [low_f, low_g] = bezout(&norm(f), &norm(g))?;
    Some([times(&lift(&low_f), &flip(g)), times(&lift(&low_g), &flip(f))])
}

/// Least squares over the reals on the multiples of some polynomials c_i.
struct Fit {
    adjoints: Vec<Vec<f64>>,
    inverse: Vec<f64>,
}

impl Fit {
    fn new(c: &[Vec<i64>]) -> Fit {
        let adjoint =
            |c: &Vec<i64>| (0..256).map(|j| if j == 0 { c[0] } else { -c[256 - j] } as f64).collect();
        let mut fit = Fit { adjoints: c.iter().map(adjoint).collect(), inverse: vec![0.0; 256] };
        fit.inverse[0] = 1.0;
        // The sum of each c_i times its adjoint is real at each root of X^256 + 1, where it is inverted.
        let d = fit.nearest(&c.iter().map(|c| c.iter().map(|&v| v as f64).collect()).collect::<Vec<_>>());
        let cos = |k: usize, j: usize| (std::f64::consts::PI * ((2 * k + 1) * j % 512) as f64 / 256.0).cos();
        let at: Vec<f64> = (0..256).map(|k| (0..256).map(|j| d[j] * cos(k, j)).sum()).collect();
        fit.inverse = (0..256).map(|j| (0..256).map(|k| cos(k, j) / at[k]).sum::<f64>() / 256.0).collect();
        fit
    }

    /// The k whose multiples c_i k lie nearest to the targets.
    fn nearest(&self, targets: &[Vec<f64>]) -> Vec<f64> {
        let mut sum = vec![0.0; 256];
        for (adjoint, target) in self.adjoints.iter().zip(targets) {
            sum.iter_mut().zip(times(adjoint, target)).for_each(|(s, v)| *s += v);
        }
        times(&sum, &self.inverse)
    }
}

/// The transform of a polynomial with small coefficients.
fn transform(a: &[i64]) -> Poly {
    let mut hat = std::array::from_fn(|j| of_signed(a[j]));
    ntt(&mut hat);
    hat
}

/// The transforms of small F and G with c_0 G - c_1 F = 1: multiples of (c_0, c_1) leave the large pair, top bits first.
fn small_bezout(c: &[Vec<i64>]) -> Option<[Poly; 2]> {
    let big = |a: &[i64]| -> Vec<BigInt> { a.iter().map(|&v| BigInt::from(v)).collect() };
    let (mut pair, fit) = (bezout(&big(&c[0]), &big(&c[1]))?, Fit::new(&c[..2]));
    let small = |a: &[BigInt], shift: u64| -> Vec<i64> {
        a.iter().map(|v| i64::try_from(v >> shift).unwrap()).collect()
    };
    loop {
        let shift = pair.iter().flatten().map(|v| v.bits()).max().unwrap().saturating_sub(40);
        let top = pair.each_ref().map(|a| small(a, shift).iter().map(|&v| v as f64).collect());
        let k: Vec<i64> = fit.nearest(&top).iter().map(|v| v.round() as i64).collect();
        if k.iter().all(|&v| v == 0) {
            return Some(pair.map(|a| transform(&small(&a, 0))));
        }
        for i in 0..2 {
            pair[i].iter_mut().zip(times(&c[i], &k)).for_each(|(a, v)| *a -= BigInt::from(v) << shift);
        }
    }
}

/// The transform of row r of w. G u_0 - F u_1 is w + k for a small k, so each u_i - c_i (w + k) = m'_i - c_i k holds
/// over the integers. Least squares give k nearly, and steps toward the range of m' give the rest.
fn row_of(passes: &[Pass], c: &[Vec<i64>], [f, g]: &[Poly; 2], r: usize) -> Option<Poly> {
    let mut near = product(g, &passes[0].shown[r]);
    sub_product(&mut near, f, &passes[1].shown[r]);
    let left = |pass: &Pass| {
        let mut left = pass.shown[r];
        sub_product(&mut left, &pass.c, &near);
        coefficients(left).iter().map(|&v| v as f64).collect()
    };
    let (mut m, fit): (Vec<Vec<f64>>, Fit) = (passes.iter().map(left).collect(), Fit::new(c));
    let mut k = vec![0.0; 256];
    for step in 0..100 {
        let beyond = |v: &f64| if step == 0 { v + 0.5 } else { 8.0 * (v - v.clamp(-9.0, 8.0)) };
        let by = fit.nearest(&m.iter().map(|m| m.iter().map(beyond).collect()).collect::<Vec<_>>());
        for i in 0..passes.len() {
            let real: Vec<f64> = c[i].iter().map(|&v| v as f64).collect();
            m[i].iter_mut().zip(times(&real, &by)).for_each(|(m, v)| *m -= v);
        }
        k.iter_mut().zip(&by).for_each(|(k, v)| *k -= v);
        let whole = transform(&k.iter().map(|v| v.round() as i64).collect::<Vec<_>>());
        let w = std::array::from_fn(|p| sub(near[p], whole[p]));
        if passes.iter().all(|pass| explains(&w, pass, r)) {
            return Some(w);
        }
    }
    None
}

/// The transforms of those rows of w that the passes fix, each with its number.
pub fn common_factor(passes: &[Pass]) -> Vec<(usize, Poly)> {
    let c: Vec<Vec<i64>> = passes.iter().map(|pass| coefficients(pass.c)).collect();
    let Some(pair) = small_bezout(&c) else { return Vec::new() };
    (0..6).filter_map(|r| Some((r, row_of(passes, &c, &pair, r)?))).collect()
}
