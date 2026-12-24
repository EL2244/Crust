//! Powers by the map x -> x^(2^64), and tables and sums on eight lanes.
use super::Acc;
use super::E;
use super::WORDS;
use super::clmul_plain;
use super::each_word;
use super::eq_table;
use super::fold;
use super::mul_k;
use super::reduce;
use crate::lanes::Best;
use crate::lanes::Lanes;
use alloc::vec;
use alloc::vec::Vec;

/// The product in E, for tables built at compile time.
const fn times(a: [u64; WORDS], b: [u64; WORDS]) -> [u64; WORDS] {
    let mut c = [0u128; 2 * WORDS - 1];
    let mut i = 0;
    while i < WORDS * WORDS {
        c[i / WORDS + i % WORDS] ^= clmul_plain(a[i / WORDS], b[i % WORDS]);
        i += 1
    }
    let f = fold(c);
    each_word!(|l| reduce(f[l]))
}
/// The images of 1, Y, Y^2 and so on under x -> x^(2^64), which fixes K.
const FROB64: [E; WORDS] = {
    let mut y = E::times_y(1).0;
    let mut i = 0;
    while i < 64 {
        y = times(y, y);
        i += 1
    }
    let mut images = [E::ONE; WORDS];
    i = 1;
    while i < WORDS {
        images[i] = E(times(images[i - 1].0, y));
        i += 1
    }
    images
};
/// x^(2^64), as a linear map over K.
fn frob64(x: E) -> E {
    let mut a = Acc::default();
    for (image, k) in FROB64.into_iter().zip(x.0) {
        a.add_prod_k(image, k)
    }
    a.reduce()
}
/// x^(2^k).
pub fn frob(x: E, k: usize) -> E {
    let x = (0..k % E::BITS / 64).fold(x, |x, _| frob64(x));
    (0..k % 64).fold(x, |x, _| x.sq())
}
/// The inverse in K, with zero for zero.
fn inv_k(a: u64) -> u64 {
    // With b_k = a^(2^k - 1), b_(2 k + 1) is (b_k^(2^k) b_k)^2 a, and the inverse a^(2^64 - 2) is the square of b_63.
    let squares = |x: u64, n: usize| (0..n).fold(x, |x, _| mul_k(x, x));
    let step = |b: u64, k: usize| mul_k(squares(mul_k(squares(b, k), b), 1), a);
    squares([1, 3, 7, 15, 31].into_iter().fold(a, step), 1)
}
/// The inverse, through the norm to K.
pub fn inv(x: E) -> E {
    // The product of the other conjugates times x is the norm, which lies in K.
    let a = frob64(x);
    let b = frob64(a);
    let others = if WORDS == 3 { a * b } else { a * b * frob64(b) };
    others.mul_k(inv_k((x * others).0[0]))
}
/// The table of scale times eq(p, x), over x below 2^len, where len is the length of p.
pub fn eq_table_scaled(p: &[E], scale: E) -> Vec<E> {
    let mut t = vec![E::ZERO; 1 << p.len()];
    t[0] = scale;
    for (k, v) in p.iter().enumerate() {
        let (low, high) = t.split_at_mut(1 << k);
        let ((low8, low), (high8, high)) = (low.as_chunks_mut(), high[..1 << k].as_chunks_mut());
        for (a, b) in low8.iter_mut().zip(high8) {
            let x = Best::load(a);
            let y = x.mul(Best::splat(*v));
            y.store(b);
            x.add(y).store(a)
        }
        for (a, b) in low.iter_mut().zip(high) {
            *b = *a * *v;
            *a += *b
        }
    }
    t
}
/// The sum of a_i b_i over the length of the shorter list.
pub fn dot(a: &[E], b: &[E]) -> E {
    let n = a.len().min(b.len());
    let ((a8, a), (b8, b)) = (a[..n].as_chunks(), b[..n].as_chunks());
    let mut rest = Acc::default();
    for (x, y) in a.iter().zip(b) {
        rest.add_prod(*x, *y)
    }
    if a8.is_empty() {
        return rest.reduce();
    }
    let mut sum = Best::empty();
    for (x, y) in a8.iter().zip(b8) {
        Best::add_prod(&mut sum, Best::load(x), Best::load(y))
    }
    Best::reduce(sum).total() + rest.reduce()
}
/// The multilinear extension of a table at p, with missing values taken as zero.
/// Panics if the table has more than 2^len values, where len is the length of p.
pub fn mle(table: &[E], p: &[E]) -> E {
    assert!(table.len() <= 1 << p.len());
    if p.len() <= 3 {
        return dot(table, &eq_table(p));
    }
    // Entry 8 i + k has the weight eq(p[3..], i) eq(p[..3], k): lane k sums over i, and then the lanes are summed.
    let (high, (eights, rest)) = (eq_table(&p[3..]), table.as_chunks());
    let last = core::array::from_fn(|k| rest.get(k).copied().unwrap_or(E::ZERO));
    let mut sum = Best::empty();
    for (x, w) in eights.iter().chain([&last]).zip(high) {
        Best::add_prod(&mut sum, Best::load(x), Best::splat(w))
    }
    let low = eq_table(&p[..3]);
    Best::reduce(sum).mul(Best::load(&core::array::from_fn(|k| low[k]))).total()
}
