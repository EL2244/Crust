//! Large linear systems modulo q, and lists of runs, on several threads.
use crate::ring::inverse_number;
use mldsa::Q;
use mldsa::ring::{mul, reduce, sub};
use rayon::prelude::*;

/// The solutions of a system of n unknowns, given as rows of n coefficients and one or more right sides. None if
/// the rows do not fix the unknowns. Further rows are not tested.
pub fn solve(mut m: Vec<Vec<u32>>, n: usize) -> Option<Vec<Vec<u32>>> {
    for col in 0..n {
        let pivot = (col..m.len()).find(|&r| m[r][col] != 0)?;
        m.swap(col, pivot);
        let k = inverse_number(m[col][col]);
        m[col][col..].iter_mut().for_each(|x| *x = mul(*x, k));
        let (top, rest) = m.split_at_mut(col + 1);
        rest.par_iter_mut().with_min_len(32).for_each(|row| {
            let k = u64::from(Q - row[col]);
            for (x, y) in row[col..].iter_mut().zip(&top[col][col..]) {
                *x = reduce(u64::from(*x) + k * u64::from(*y));
            }
        });
    }
    let back = |side: usize| {
        let mut x = vec![0; n];
        for r in (0..n).rev() {
            x[r] = (r + 1..n).fold(m[r][side], |s, c| sub(s, mul(m[r][c], x[c])));
        }
        x
    };
    Some((n..m.first()?.len()).map(back).collect())
}

/// The results of run on 0 to count - 1, in order, on threads with room for the parties of the crates.
pub fn each<T: Send>(count: usize, run: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let pool = rayon::ThreadPoolBuilder::new().stack_size(32 << 20).build().unwrap();
    pool.install(|| (0..count).into_par_iter().map(&run).collect())
}
