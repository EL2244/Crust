//! Public elements and matrices modulo 2^128, for wide wires.
use crate::base::Matrix;
use crate::base::Wide;
use crate::points;
use crate::points::Element;

/// An element of GR(2^128, 8).
pub(crate) type Big = [u128; 8];

/// An element with small coordinates, which keep their sign.
pub(crate) fn big(a: &Element) -> Big {
    let mut out = [0; 8];
    for c in 0..8 {
        out[c] = a[c] as i64 as u128;
    }
    out
}

fn double(a: &Big) -> Big {
    let top = 0u128.wrapping_sub(a[7]);
    [top, a[0].wrapping_add(top), a[1], a[2].wrapping_add(top), a[3].wrapping_add(top), a[4], a[5], a[6]]
}

fn sub(a: &Big, b: &Big) -> Big {
    let mut out = [0; 8];
    for c in 0..8 {
        out[c] = a[c].wrapping_sub(b[c]);
    }
    out
}

pub(crate) fn mul(a: &Big, b: &Big) -> Big {
    let (mut out, mut shifted) = ([0u128; 8], *a);
    for c in 0..8 {
        for d in 0..8 {
            out[d] = out[d].wrapping_add(shifted[d].wrapping_mul(b[c]));
        }
        shifted = double(&shifted);
    }
    out
}

/// The inverse modulo 2^64, and one more step of Newton's rule.
fn inverse(a: &Big) -> Big {
    let mut low = [0; 8];
    for c in 0..8 {
        low[c] = a[c] as u64;
    }
    let out = big(&points::inverse::<Wide>(&low));
    mul(&out, &sub(&big(&points::constant(2)), &mul(a, &out)))
}

/// As points::lagrange, on nodes with small coordinates.
pub(crate) fn lagrange(nodes: &[Element], at: &[Element]) -> Vec<Big> {
    let (n, one) = (nodes.len(), big(&points::constant(1)));
    let (mut below, mut out, mut after) =
        (Vec::with_capacity(n), Vec::with_capacity(n * at.len()), vec![one; n + 1]);
    for i in 0..n {
        let mut product = one;
        for k in 0..n {
            if k != i {
                product = mul(&product, &sub(&big(&nodes[i]), &big(&nodes[k])));
            }
        }
        below.push(inverse(&product));
    }
    for x in 0..at.len() {
        for k in 0..n {
            after[n - 1 - k] = mul(&after[n - k], &sub(&big(&at[x]), &big(&nodes[n - 1 - k])));
        }
        let mut before = one;
        for i in 0..n {
            out.push(mul(&below[i], &mul(&before, &after[i + 1])));
            before = mul(&before, &sub(&big(&at[x]), &big(&nodes[i])));
        }
    }
    out
}

/// A matrix from its entries, row after row.
pub(crate) fn matrix(at: &[u128], cols: usize) -> Matrix {
    let mut out = Matrix::new(at.len() / cols.max(1), cols);
    out.high = vec![0; at.len()];
    for i in 0..at.len() {
        out.at[i] = at[i] as u64;
        out.high[i] = (at[i].wrapping_sub(at[i] as i64 as u128) >> 64) as u64;
    }
    out
}

/// As points::expand.
pub(crate) fn expand(elements: &[Big], cols: usize) -> Matrix {
    let mut out = vec![0; 64 * elements.len()];
    for i in 0..elements.len() {
        let mut column = elements[i];
        for c in 0..8 {
            for d in 0..8 {
                out[(i / cols * 8 + d) * cols * 8 + i % cols * 8 + c] = column[d];
            }
            column = double(&column);
        }
    }
    matrix(&out, 8 * cols)
}

/// The inverse of a square matrix with n rows that is a unit modulo 2.
pub(crate) fn invert(at: &[u128], n: usize) -> Vec<u128> {
    let (mut a, mut out) = (at.to_vec(), vec![0u128; n * n]);
    for i in 0..n {
        out[i * n + i] = 1;
    }
    for c in 0..n {
        let mut pivot = c;
        while pivot + 1 < n && a[pivot * n + c] & 1 == 0 {
            pivot += 1;
        }
        let mut by = a[pivot * n + c];
        for _ in 0..6usize {
            by = by.wrapping_mul(2u128.wrapping_sub(a[pivot * n + c].wrapping_mul(by)));
        }
        for k in 0..n {
            a.swap(c * n + k, pivot * n + k);
            out.swap(c * n + k, pivot * n + k);
            (a[c * n + k], out[c * n + k]) = (a[c * n + k].wrapping_mul(by), out[c * n + k].wrapping_mul(by));
        }
        for r in 0..n {
            let factor = a[r * n + c];
            for k in 0..if r == c || factor == 0 { 0 } else { n } {
                a[r * n + k] = a[r * n + k].wrapping_sub(factor.wrapping_mul(a[c * n + k]));
                out[r * n + k] = out[r * n + k].wrapping_sub(factor.wrapping_mul(out[c * n + k]));
            }
        }
    }
    out
}

/// The matrix whose column i is the element with Tr(z^i y) = 1 and the other seven such traces zero.
pub(crate) fn duals() -> Matrix {
    let (t, mut at) = (points::traces::<Wide>(), vec![0; 64]);
    for i in 0..64 {
        at[i] = t[i / 8 + i % 8] as i64 as u128;
    }
    matrix(&invert(&at, 8), 8)
}
