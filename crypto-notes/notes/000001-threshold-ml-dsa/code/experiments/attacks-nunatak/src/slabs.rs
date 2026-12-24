//! A short polynomial s from values y = c s + e with sparse c and errors e of size at most h. The fit makes the sum
//! of the p-th powers of the errors least, for p = 2, 4, 8, ..., 64, which moves it toward the middle of what the bounds
//! allow.

/// The places and signs of s in coefficient i of c s.
fn row(c: &[(usize, f64)], i: usize) -> impl Iterator<Item = (usize, f64)> + '_ {
    c.iter().map(move |&(k, sign)| if k <= i { (i - k, sign) } else { (i + 256 - k, -sign) })
}

/// The x with m x = b for a symmetric positive matrix of 256 rows, by Cholesky's method.
fn solve(mut m: Vec<f64>, mut b: Vec<f64>) -> Vec<f64> {
    for j in 0..256 {
        for i in j..256 {
            let rest = m[256 * i + j] - (0..j).map(|k| m[256 * i + k] * m[256 * j + k]).sum::<f64>();
            m[256 * i + j] = if i == j { rest.sqrt() } else { rest / m[256 * j + j] };
        }
    }
    for i in 0..256 {
        b[i] = (b[i] - (0..i).map(|k| m[256 * i + k] * b[k]).sum::<f64>()) / m[257 * i];
    }
    for i in (0..256).rev() {
        b[i] = (b[i] - (i + 1..256).map(|k| m[256 * k + i] * b[k]).sum::<f64>()) / m[257 * i];
    }
    b
}

/// The estimate of s, rounded into [-4, 4], modulo q. Each sample is c and y.
pub fn fit(samples: &[(&[i32], &[f64])], h: f64) -> Vec<u32> {
    let sparse = |c: &[i32]| (0..256).filter(|&k| c[k] != 0).map(|k| (k, f64::from(c[k]))).collect();
    let cs: Vec<Vec<(usize, f64)>> = samples.iter().map(|s| sparse(s.0)).collect();
    let errors = |x: &[f64]| -> Vec<f64> {
        let one = |n: usize, i: usize| samples[n].1[i] - row(&cs[n], i).map(|(k, a)| a * x[k]).sum::<f64>();
        (0..256 * cs.len()).map(|at| one(at / 256, at % 256) / h).collect()
    };
    let mut x = vec![0.0; 256];
    for p in [2, 4, 8, 16, 32, 64] {
        for _ in 0..if p == 2 { 1 } else { 6 } {
            let (r, mut m, mut b) = (errors(&x), vec![0.0; 256 * 256], vec![0.0; 256]);
            for (at, r) in r.iter().enumerate() {
                let (w, a) = (r.powi(p - 2), row(&cs[at / 256], at % 256).collect::<Vec<(usize, f64)>>());
                for &(i, s) in a.iter().filter(|_| w > 1e-9) {
                    b[i] += w * r * s;
                    a.iter().for_each(|&(j, t)| m[256 * i + j] += w * s * t);
                }
            }
            let step = solve(m, b);
            let sum = |r: &[f64]| r.iter().map(|r| r.powi(p)).sum::<f64>();
            let moved =
                |t: f64| (0..256).map(|i| x[i] + t * h * step[i] / f64::from(p - 1)).collect::<Vec<f64>>();
            let better = (0..10).map(|k| moved(0.5f64.powi(k))).find(|y| sum(&errors(y)) < sum(&r));
            x = better.unwrap_or(x);
        }
    }
    x.iter().map(|v| mldsa::ring::from_signed((v.round() as i32).clamp(-4, 4))).collect()
}
