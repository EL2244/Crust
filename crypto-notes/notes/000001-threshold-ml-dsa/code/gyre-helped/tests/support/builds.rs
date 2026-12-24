//! The image of a key as other builds form it, from the specification's formula and with no transform or product of
//! the crate.
#![allow(dead_code)]
use gyre_helped::field::{add, mul, pow};
use gyre_helped::hash::bytes_of;
use gyre_helped::key::{E_VALUES, Public, SET, V_E, V_LEN};
use mldsa::ring::Matrix;

/// A build: its matrix for the key's seed, the slot that stands at each place of V, of K as it is read, of sigma as
/// key generation lays it and of sigma as round 3 reads it, a factor on sigma, and a in Z^11 = a.
#[derive(Clone, Copy)]
pub struct Build {
    pub name: &'static str,
    pub matrix: fn(&Public) -> Matrix,
    pub slot: fn(usize) -> usize,
    pub key: fn(usize) -> usize,
    pub laid: fn(usize) -> usize,
    pub read: fn(usize) -> usize,
    pub factor: u32,
    pub tail: u32,
}

fn own(public: &Public) -> Matrix {
    public.stock().a.clone()
}

fn unrelated(public: &Public) -> Matrix {
    let mut rho = *public.rho();
    rho[0] ^= 1;
    mldsa::sample::expand_a(SET, &rho)
}

fn one_value_moved(public: &Public) -> Matrix {
    let mut a = own(public);
    a.rows[5][4][255] = add(a.rows[5][4][255], 1);
    a
}

/// This build.
pub const SAME: Build = Build {
    name: "this build",
    matrix: own,
    slot: |p| p,
    key: |p| p,
    laid: |p| p,
    read: |p| p,
    factor: 1,
    tail: 2,
};

/// Builds that differ from it in the matrix, all of it or one value.
pub const MATRICES: [Build; 2] = [
    Build { name: "an unrelated matrix", matrix: unrelated, ..SAME },
    Build { name: "one value of the matrix", matrix: one_value_moved, ..SAME },
];

/// Builds that differ from it in an order of the slots or in the form of elements.
pub const ORDERS: [Build; 8] = [
    Build { name: "slots reversed", slot: |p| 255 - p, ..SAME },
    Build { name: "slots negated", slot: |p| (256 - p) % 256, ..SAME },
    Build { name: "two slots swapped", slot: |p| if p < 254 { p } else { 509 - p }, ..SAME },
    Build { name: "K read in reverse", key: |p| 255 - p, ..SAME },
    Build { name: "sigma laid and read in reverse", laid: |p| 255 - p, read: |p| 255 - p, ..SAME },
    Build { name: "sigma read in reverse", read: |p| 255 - p, ..SAME },
    Build { name: "sigma times 2^32", factor: 4_193_792, ..SAME },
    Build { name: "another field of the locks", tail: 4, ..SAME },
];

type Element = [u32; 11];

fn times(a: Element, b: Element, tail: u32) -> Element {
    let mut out = [0; 11];
    for i in 0..11 {
        for j in 0..11 {
            let product = mul(mul(a[i], b[j]), if i + j < 11 { 1 } else { tail });
            out[(i + j) % 11] = add(out[(i + j) % 11], product);
        }
    }
    out
}

fn sum(list: impl Iterator<Item = Element>) -> Element {
    list.fold([0; 11], |s, x| std::array::from_fn(|i| add(s[i], x[i])))
}

/// The bytes of the image. V holds the first 308 values of t, and then in each slot the values of the first five
/// polynomials of t at the slot's root and those of A times them. Sigma holds 8 and 16 times these. Slot p of FIPS 204
/// has the root 1753^(2 BitRev8(p) + 1).
pub fn image(build: &Build, public: &Public) -> Vec<u8> {
    let (t, a) = (public.t(), (build.matrix)(public));
    let mut v: Vec<Element> = t[..E_VALUES].as_chunks::<11>().0.to_vec();
    for place in 0..256 {
        let p = (build.slot)(place);
        let root = pow(1753, 2 * (p as u8).reverse_bits() as u32 + 1);
        let at = |i: usize| t[256 * i..256 * i + 256].iter().rev().fold(0, |s, &c| add(mul(s, root), c));
        let first = [0, 1, 2, 3, 4].map(at);
        let row = |r: usize| (0..5).fold(0, |s, i| add(s, mul(a.rows[r][i][p], first[i])));
        v.push(std::array::from_fn(|i| if i < 5 { first[i] } else { row(i - 5) }));
    }
    let k = |p: usize| if p < V_E { v[p] } else { v[V_E + (build.key)(p - V_E)] };
    let base = |p: usize| std::array::from_fn(|i| mul(v[V_E + p][i], if i < 5 { 8 } else { 16 }));
    let product = |p: usize| times(k(V_E + p), base(p), build.tail).map(|x| mul(x, build.factor));
    let sigma: Vec<Element> = (0..256).map(|p| product((build.laid)(p))).collect();
    let tag = sum((0..V_LEN).map(|p| times(k(p), v[p], build.tail)));
    let undo = gyre_helped::field::inverse(build.factor);
    let term = sum((0..256).map(|p| sigma[(build.read)(p)].map(|x| mul(x, mul(undo, v[V_E + p][0])))));
    bytes_of([v, sigma, vec![tag, term]].concat().as_flattened())
}
