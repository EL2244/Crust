//! Powers, tables and sums in E, one element at a time.
use super::Acc;
use super::E;
use alloc::vec;
use alloc::vec::Vec;

/// x^(2^k).
pub fn frob(mut x: E, k: usize) -> E {
    for _ in 0..k % E::BITS {
        x = x.sq()
    }
    x
}
/// x^(2^BITS - 2).
pub fn inv(x: E) -> E {
    // After the step for i, r is x^(2^i - 1).
    let mut r = x;
    for _ in 2..E::BITS {
        r = r.sq() * x
    }
    r.sq()
}
/// Splits the first `half` entries by one more variable v.
fn split(t: &mut [E], half: usize, v: E) {
    for i in 0..half {
        let (all, high) = (t[i], t[i] * v);
        t[i] = all + high;
        t[half + i] = high
    }
}
/// The table of scale times eq(p, x), over x below 2^len, where len is the length of p.
pub fn eq_table_scaled(p: &[E], scale: E) -> Vec<E> {
    let mut t = vec![E::ZERO; 1 << p.len()];
    t[0] = scale;
    for k in 0..p.len() {
        split(&mut t, 1 << k, p[k])
    }
    t
}
/// The sum of a_i b_i over the length of the shorter list.
pub fn dot(a: &[E], b: &[E]) -> E {
    let mut sum = Acc::default();
    for i in 0..a.len().min(b.len()) {
        sum.add_prod(a[i], b[i])
    }
    sum.reduce()
}
/// The multilinear extension of a table at p, with missing values taken as zero.
/// Panics if the table has more than 2^len values, where len is the length of p.
pub fn mle(table: &[E], p: &[E]) -> E {
    assert!(table.len() <= 1 << p.len());
    dot(table, &eq_table_scaled(p, E::ONE))
}
