//! Elimination over F_q, for the plays that read equations from a lock.
use gyre_helped::field::{inverse, mul, sub};

/// Solves m x = rhs over F_q for several right sides, by elimination; None if singular.
pub fn solve(mut m: Vec<Vec<u32>>, n: usize) -> Option<Vec<Vec<u32>>> {
    let rows = m.len();
    for c in 0..n {
        let p = (c..rows).find(|&r| m[r][c] != 0)?;
        m.swap(c, p);
        let i = inverse(m[c][c]);
        for v in m[c].iter_mut() {
            *v = mul(*v, i);
        }
        let pivot = m[c].clone();
        for r in 0..rows {
            if r != c && m[r][c] != 0 {
                let f = m[r][c];
                for k in c..pivot.len() {
                    m[r][k] = sub(m[r][k], mul(f, pivot[k]));
                }
            }
        }
    }
    Some(m.into_iter().take(n).map(|r| r[n..].to_vec()).collect())
}
