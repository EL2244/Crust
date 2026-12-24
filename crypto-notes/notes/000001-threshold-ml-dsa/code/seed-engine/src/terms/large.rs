//! Forms and terms modulo the large prime.
use super::Part;
use crate::large;
use crate::program::Form;
use crate::program::Step;
use crate::store::Data;
use crate::store::Store;

/// The sum plus the products of count pairs, reduced.
#[inline(always)]
fn add_products(sum: u64, x: &[u64], s: &[u64], count: usize) -> u64 {
    let mut out = sum as u128;
    for b in 0..count {
        out = out.wrapping_add((x[b] as u128).wrapping_mul(s[b] as u128));
    }
    large::reduce(out)
}

/// Coefficient i of the sum over l of x_l(X) s_l(1 / X) modulo X^256 + 1, plus first.
fn coefficient(first: u64, x: &[u64], s: &[u64], i: usize) -> u64 {
    let (mut plus, mut minus) = (first, 0);
    for l in 0..s.len() / 256 {
        let (x, s) = (&x[256 * l..256 * (l + 1)], &s[256 * l..256 * (l + 1)]);
        plus = add_products(plus, &x[i..], s, 256 - i);
        minus = add_products(minus, x, &s[256 - i..], i);
    }
    large::sub(large::reduce(plus as u128), minus)
}

/// Adds the first coefficients of that sum.
fn add_star(out: &mut [u64], x: &[u64], s: &[u64]) {
    for i in 0..out.len() {
        out[i] = coefficient(out[i], x, s, i);
    }
}

/// Adds residues.
pub fn add_residues(x: &mut [u64], y: &[u64]) {
    for i in 0..x.len() {
        x[i] = large::add(x[i], y[i]);
    }
}

/// Adds elements of the check ring.
pub fn add_elements(x: &mut [large::Six], y: &[large::Six]) {
    for i in 0..x.len() {
        x[i] = x[i].plus(&y[i]);
    }
}

/// Adds products lane by lane.
fn add_lanes(out: &mut [u64], a: &[u64], b: &[u64]) {
    for i in 0..out.len() {
        out[i] = large::add(out[i], large::mul(a[i], b[i]));
    }
}

/// Takes residues away.
pub fn take_residues(x: &mut [u64], y: &[u64]) {
    for i in 0..y.len() {
        x[i] = large::sub(x[i], y[i]);
    }
}

/// The points of a form, or of its linear part alone.
pub fn evaluate(store: &Store, count: usize, form: &Form, products: bool) -> Vec<u64> {
    let mut out = vec![0; count];
    if let Some(a) = form.linear {
        out.copy_from_slice(store.point(a).wide());
    }
    for t in 0..if products { form.products.len() } else { 0 } {
        let (a, b) = form.products[t];
        add_lanes(&mut out, store.point(a).wide(), store.point(b).wide());
    }
    if let (Some((x, s)), true) = (form.star, products) {
        add_star(&mut out, store.point(x).wide(), store.point(s).wide());
    }
    out
}

/// The points of the form of a place, or zeros for elements that were handed in.
fn formed(store: &Store, step: &Step) -> Vec<u64> {
    if let Some(form) = &step.form {
        evaluate(store, step.count, form, true)
    } else {
        vec![0; 6 * step.count]
    }
}

/// Writes the coefficients of elements.
fn put_elements(out: &mut [u64], x: &[large::Six]) {
    for i in 0..6 * x.len() {
        out[i] = x[i / 6].0[i % 6];
    }
}

/// Takes a mask away.
fn unmask(out: &mut [u64], mask: &Data) {
    take_residues(out, mask.wide());
    let x = mask.large();
    for i in 0..6 * x.len() {
        out[i] = large::sub(out[i], x[i / 6].0[i % 6]);
    }
}

/// The term of a place: its form, or the elements that were handed in, less the mask, times the weight.
pub fn term(store: &Store, step: &Step, handed: &Data, weight: u64) -> Part {
    let mut out = formed(store, step);
    put_elements(&mut out, handed.large());
    if let Some(mask) = step.mask {
        unmask(&mut out, store.point(mask));
    }
    for i in 0..out.len() {
        out[i] = large::mul(out[i], weight);
    }
    Part::Large(out)
}
