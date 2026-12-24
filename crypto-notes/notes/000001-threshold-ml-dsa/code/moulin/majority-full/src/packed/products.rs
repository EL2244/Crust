//! Products of the first fold (step 2 of Algorithm 2 in specs/moulin-majority.md) for the first part of a packed
//! check, whose vector y ends with elements of Kp. In a plain batch each entry of y is a value mod P, and the
//! transforms of the check take y one value to a column. In the packed batch the first part ends y with
//! Upsilon_0 to Upsilon_(c - 1), which are elements of Kp = F_P\[Z\]/(Z^8 - 7). These functions therefore
//! split y into its values mod P, with 0 at those places, and this tail. The product of the tail with x is
//! the sum, over the eight coefficients c, of coefficient c of the tail times x, multiplied by Z^c. It is
//! computed only on the few columns that the tail reaches.
use crate::engine::check::{first_products, fold};
use crate::field::{Ext, Fp, Kp};
use crate::secret::Secret;

/// x times Z^c in Kp, where Z^8 = 7.
fn times_z(x: Kp, c: usize) -> Kp {
    let mut out = x;
    for _ in 0..c {
        let a = out.0;
        out = Ext([a[7] * Fp::residue(7), a[0], a[1], a[2], a[3], a[4], a[5], a[6]]);
    }
    out
}

/// The columns that hold the tail, in the order of the tail's entries, for pieces of k2 entries. A tail no
/// longer than k2 meets each column at most once.
fn tail_columns(k2: usize, at: usize, count: usize) -> Vec<usize> {
    let mut columns = Vec::with_capacity(count);
    for i in 0..count {
        columns.push((at + i) % k2);
    }
    columns
}

/// The entries of x in these columns, piece by piece, and coefficient c of each tail element at its place
/// there, with 0 elsewhere.
fn sub_lists(
    k1: usize,
    x: &[Kp],
    columns: &[usize],
    at: usize,
    tail: &[Kp],
    c: usize,
) -> (Secret<Vec<Kp>>, Secret<Vec<Fp>>) {
    let (k2, width) = (x.len() / k1, columns.len());
    let mut xs = Secret::new(Vec::with_capacity(k1 * width));
    let mut ys = Secret::new(vec![Fp::ZERO; k1 * width]);
    for j in 0..k1 {
        for o in 0..width {
            xs.push(x[k2 * j + columns[o]]);
        }
    }
    for i in 0..tail.len() {
        let place = at + i;
        ys[width * (place / k2) + i] = tail[i].0[c];
    }
    (xs, ys)
}

/// The values H = <X, Y> at e_2 to e_(2 k1 - 1), as `first_products` gives them, for a y whose entries from
/// `at` to `at + tail.len() - 1` are the elements of `tail`. The caller passes `y` with 0 at those places,
/// and the tail must be no longer than k2, the length of a piece.
pub fn tailed_products(k1: usize, x: &[Kp], y: &[Fp], at: usize, tail: &[Kp]) -> Secret<Vec<Kp>> {
    let k2 = x.len() / k1;
    assert!(
        tail.len() <= k2 && at + tail.len() <= x.len() && y.len() == x.len(),
        "the tail lies inside one or two pieces"
    );
    let mut products = first_products(k1, x, y);
    if tail.is_empty() {
        return products;
    }
    let columns = tail_columns(k2, at, tail.len());
    for c in 0..8 {
        let (xs, ys) = sub_lists(k1, x, &columns, at, tail, c);
        let part = first_products(k1, &xs, &ys);
        for e in 0..products.len() {
            products[e] = products[e] + times_z(part[e], c);
        }
    }
    products
}

/// The first-fold coin step (step 3 of Algorithm 2) on the first part: X(r) and Y(r) from the weights of the
/// pieces at r, each after its element of the pair, as `fold` gives them, with the tail's elements added to
/// Y(r).
pub fn tailed_fold(
    weights: &[Kp],
    x: &[Kp],
    y: &[Fp],
    at: usize,
    tail: &[Kp],
    pair: [Kp; 2],
) -> (Secret<Vec<Kp>>, Secret<Vec<Kp>>) {
    let k2 = y.len() / weights.len();
    let (folded_x, mut folded_y) = fold(weights, x, y, pair);
    for i in 0..tail.len() {
        let place = at + i;
        folded_y[1 + place % k2] = folded_y[1 + place % k2] + weights[place / k2] * tail[i];
    }
    (folded_x, folded_y)
}
