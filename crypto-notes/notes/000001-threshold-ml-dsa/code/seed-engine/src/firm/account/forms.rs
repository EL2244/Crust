//! Vectors of an account: sums, weights and byte forms.
use super::*;

pub(super) fn scale_k(x: &mut [K], a: &K) {
    for i in 0..x.len() {
        x[i] = x[i].times(a);
    }
}

pub(super) fn scale_f(x: &mut [F], a: u32) {
    for i in 0..x.len() {
        x[i] = x[i].scale(a);
    }
}

pub(super) fn scale_p(x: &mut [P], a: u32) {
    for i in 0..x.len() {
        x[i] = x[i].scale(a);
    }
}

pub(super) fn scale_l(x: &mut [Lam], w: &Lam, n: usize) {
    for i in 0..x.len() {
        x[i] = x[i].times(w, n);
    }
}

/// a x, for a factor a in the base field of a whole ring.
pub(super) fn scaled(terms: &Terms, x: &Data, a: u32) -> Data {
    let mut out = copy(x);
    match &mut out {
        Data::K(x) => scale_k(x, &K::embed(terms.small(), a as u8)),
        Data::F(x) => scale_f(x, a),
        Data::P(x) => scale_p(x, a),
        _ => {}
    }
    out
}

/// The weight of sender j over a panel at slot 0 times whole values.
pub(super) fn weighed(terms: &Terms, ring: Ring, x: &Data, panel: Set, j: usize) -> Data {
    if let (Ring::L(n), Data::L(x)) = (ring, x) {
        let (e, mut out) = (terms.small(), x.clone());
        let w = Lam::embed(&Lam::powers(e, n), &gr::lagrange(e, panel, j, terms.slot(0)), n);
        scale_l(&mut out, &w, n);
        return Data::L(out);
    }
    scaled(terms, x, loads::weight(terms, class(ring), panel, j, 0))
}

/// The count of whole values.
pub(super) fn len(x: &Data) -> usize {
    x.k().len() + x.f().len() + x.p().len() + x.l().len() + x.large().len()
}

/// n for values modulo 2^n, and else 0.
pub(super) fn width(ring: Ring) -> usize {
    if let Ring::Z(n) | Ring::L(n) = ring { n } else { 0 }
}

/// The byte that names a ring in the names of rows: its class, and for values modulo 2^n eight times n more.
pub(super) fn mark(ring: Ring) -> u8 {
    class(ring) as u8 + 8 * (width(ring) % 32) as u8
}

/// Zero in the ring of an element.
pub(super) fn x_zero(x: &Data) -> Data {
    match x {
        Data::K(_) => Data::K(vec![K::ZERO]),
        Data::F(_) => Data::F(vec![F::ZERO]),
        Data::P(_) => Data::P(vec![P::ZERO]),
        Data::L(_) => Data::L(vec![Lam::ZERO]),
        _ => Data::Large(vec![Six::default()]),
    }
}

pub(super) fn put_wide(out: &mut Vec<u8>, x: &[u64], bits: usize) {
    let mut low = x.to_vec();
    crate::lifts::cut(&mut low, bits);
    wire::put_wide(out, &low, bits);
    low.zeroize();
}

pub(super) fn put_l(out: &mut Vec<u8>, x: &[Lam], bits: usize) {
    for i in 0..x.len() {
        let mut low = x[i];
        crate::lifts::cut(&mut low.0, bits);
        wire::put_wide(out, &low.0, bits);
        low.zeroize();
    }
}

pub(super) fn put_large(out: &mut Vec<u8>, x: &[Six]) {
    let mut values = Vec::with_capacity(6 * x.len());
    fit::flat_large(&mut values, x);
    wire::put_wide(out, &values, 49);
    values.zeroize();
}

pub(super) fn put_p(out: &mut Vec<u8>, x: &[P]) {
    let mut values = Vec::with_capacity(fp::DEGREE * x.len());
    fit::flat_p(&mut values, x);
    wire::put_values(out, &values, 10);
    values.zeroize();
}

/// The byte form of count public values.
pub(super) fn put(out: &mut Vec<u8>, ring: Ring, x: &Data) {
    match x {
        Data::Wide(x) => put_wide(out, x, width(ring)),
        Data::L(x) => put_l(out, x, width(ring)),
        Data::Large(x) => put_large(out, x),
        Data::K(x) => tally::put_k(out, x),
        Data::F(x) => tally::put_f(out, x),
        Data::P(x) => put_p(out, x),
        _ => wire::put_values(out, x.residues(), 10),
    }
}

/// The elements from..from + count.
pub(super) fn cut(x: &Data, from: usize, count: usize) -> Data {
    match x {
        Data::K(x) => Data::K(x[from..from + count].to_vec()),
        Data::F(x) => Data::F(x[from..from + count].to_vec()),
        Data::P(x) => Data::P(x[from..from + count].to_vec()),
        Data::L(x) => Data::L(x[from..from + count].to_vec()),
        Data::Large(x) => Data::Large(x[from..from + count].to_vec()),
        _ => Data::Residues(x.residues()[from..from + count].to_vec()),
    }
}

pub(super) fn minus_wide(x: &mut [u64], b: &[u64]) {
    for i in 0..x.len() {
        x[i] = x[i].wrapping_sub(b[i]);
    }
}

pub(super) fn minus_l(x: &mut [Lam], b: &[Lam], bits: usize) {
    for i in 0..x.len() {
        x[i] = x[i].minus(&b[i], bits);
    }
}

pub(super) fn minus_large(x: &mut [Six], b: &[Six]) {
    for i in 0..x.len() {
        x[i] = x[i].minus(&b[i]);
    }
}

pub(super) fn minus_k(x: &mut [K], b: &[K]) {
    for i in 0..x.len() {
        x[i] = x[i].plus(&b[i]);
    }
}

pub(super) fn minus_f(x: &mut [F], b: &[F]) {
    for i in 0..x.len() {
        x[i] = x[i].minus(&b[i]);
    }
}

pub(super) fn minus_p(x: &mut [P], b: &[P]) {
    for i in 0..x.len() {
        x[i] = x[i].minus(&b[i]);
    }
}

pub(super) fn minus_short(x: &mut [u32], b: &[u32]) {
    for i in 0..x.len() {
        x[i] = fp::sub(x[i], b[i]);
    }
}

/// a - b, for vectors modulo p or 2^n or over a check ring.
pub(super) fn minus(ring: Ring, a: &Data, b: &Data) -> Data {
    let mut out = copy(a);
    match &mut out {
        Data::Wide(x) => minus_wide(x, b.wide()),
        Data::L(x) => minus_l(x, b.l(), width(ring)),
        Data::Large(x) => minus_large(x, b.large()),
        Data::K(x) => minus_k(x, b.k()),
        Data::F(x) => minus_f(x, b.f()),
        Data::P(x) => minus_p(x, b.p()),
        Data::Residues(x) => minus_short(x, b.residues()),
        _ => {}
    }
    out
}
