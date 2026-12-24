//! Bits without adders. A bit of an element y of K = GF(2^64) is the trace of a multiple of y, and an element has
//! trace 0 exactly if it has the form u^2 + u.

use prime_rows::field::kmul;
use std::sync::OnceLock;

fn trace(y: u64) -> u64 {
    (0..64).fold((0, y), |(t, s), _| (t ^ s, kmul(s, s))).0
}

/// Solves the linear system whose columns are given, for each target in the span.
fn solve(columns: &[u64], targets: &[u64]) -> Vec<u64> {
    let mut basis: Vec<(u64, u64)> = vec![];
    let reduce = |basis: &[(u64, u64)], (v, c): (u64, u64)| {
        basis.iter().fold((v, c), |x, b| if x.0 ^ b.0 < x.0 { (x.0 ^ b.0, x.1 ^ b.1) } else { x })
    };
    for (i, v) in columns.iter().enumerate() {
        let new = reduce(&basis, (*v, 1 << i));
        if new.0 != 0 {
            basis.push(new);
            basis.sort_by_key(|b| std::cmp::Reverse(b.0));
        }
    }
    targets.iter().map(|t| reduce(&basis, (*t, 0)).1).collect()
}

/// An element of trace 1.
pub fn odd() -> u64 {
    static T: OnceLock<u64> = OnceLock::new();
    *T.get_or_init(|| (0..64).map(|i| 1 << i).find(|x| trace(*x) == 1).unwrap())
}

/// The element b with trace(b y) = bit j of y.
pub fn dual(j: usize) -> u64 {
    static T: OnceLock<Vec<u64>> = OnceLock::new();
    let column = |i: usize| (0..64).fold(0, |c, k| c | trace(kmul(1 << i, 1 << k)) << k);
    T.get_or_init(|| solve(&(0..64).map(column).collect::<Vec<_>>(), &(0..64).map(|j| 1 << j).collect::<Vec<_>>()))[j]
}

/// An element u with u^2 + u = v, if v has trace 0.
pub fn root(v: u64) -> u64 {
    static T: OnceLock<Vec<[u64; 256]>> = OnceLock::new();
    let tables = T.get_or_init(|| {
        let columns: Vec<u64> = (0..64).map(|i| kmul(1 << i, 1 << i) ^ 1 << i).collect();
        let even: Vec<u64> = (0..64).map(|i| 1 << i ^ trace(1 << i) * odd()).collect();
        let roots = solve(&columns, &even);
        let table = |r: &[u64]| std::array::from_fn(|byte| (0..8).filter(|i| byte >> i & 1 == 1).fold(0, |u, i| u ^ r[i]));
        roots.chunks(8).map(table).collect()
    });
    tables.iter().zip(v.to_le_bytes()).fold(0, |u, (t, byte)| u ^ t[byte as usize])
}
