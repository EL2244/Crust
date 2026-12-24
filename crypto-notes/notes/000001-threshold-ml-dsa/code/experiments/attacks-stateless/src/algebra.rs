//! From what an attack shows to s1, and from s1 to a signature that stock verifiers accept.
use crate::NEVER;
use mldsa::encode::pk_decode;
use mldsa::ring::{add, add_assign, centre, from_signed, intt, mul, multiply, ntt, sub, sub_assign};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{Poly, PublicKey, Q, Set, hash};

const SET: Set = Set::MlDsa65;

/// The inverse of a nonzero value modulo q.
pub fn inverse_of(value: u32) -> u32 {
    let (mut base, mut e, mut r) = (value, Q - 2, 1);
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, base);
        }
        (base, e) = (mul(base, base), e >> 1);
    }
    r
}

/// The inverse in R_q, if there is one.
pub fn inverse(d: &Poly) -> Option<Poly> {
    let mut x = *d;
    ntt(&mut x);
    for v in x.iter_mut() {
        if *v == 0 {
            return None;
        }
        *v = inverse_of(*v);
    }
    intt(&mut x);
    Some(x)
}

/// a - b.
pub fn minus(a: &Poly, b: &Poly) -> Poly {
    let mut out = *a;
    sub_assign(&mut out, b);
    out
}

/// k a.
pub fn scaled(a: &Poly, k: i32) -> Poly {
    a.map(|v| mul(v, from_signed(k)))
}

/// The polynomials of a vector of 256 n values.
pub fn polys(values: &[u32]) -> Vec<Poly> {
    values.as_chunks::<256>().0.to_vec()
}

/// Each polynomial of a, divided by d.
pub fn divide(a: &[Poly], d: &Poly) -> Option<Vec<Poly>> {
    let u = inverse(d)?;
    Some(a.iter().map(|p| multiply(p, &u)).collect())
}

/// The one solution modulo q of a linear system. Each row holds the factors of the unknowns and then its right side.
/// None if the rows leave an unknown free or contradict each other.
pub fn solve(mut rows: Vec<Vec<u32>>, unknowns: usize) -> Option<Vec<u32>> {
    for col in 0..unknowns {
        let pivot = (col..rows.len()).find(|&r| rows[r][col] != 0)?;
        rows.swap(col, pivot);
        let inv = inverse_of(rows[col][col]);
        let top: Vec<u32> = rows[col][col..].iter().map(|&v| mul(v, inv)).collect();
        for (r, row) in rows.iter_mut().enumerate() {
            let factor = row[col];
            if r == col {
                row[col..].copy_from_slice(&top);
            } else if factor != 0 {
                for (v, &t) in row[col..].iter_mut().zip(&top) {
                    *v = sub(*v, mul(factor, t));
                }
            }
        }
    }
    let fits = rows[unknowns..].iter().all(|row| row[unknowns] == 0);
    fits.then(|| rows[..unknowns].iter().map(|row| row[unknowns]).collect())
}

/// The sum modulo q of vectors of one length.
pub fn sum(parts: &[&[u32]]) -> Vec<u32> {
    (0..parts[0].len()).map(|i| parts.iter().fold(0, |s, p| add(s, p[i]))).collect()
}

/// Signs from s1 and the public key alone, with hints made from public values.
pub fn sign_with(pk: &[u8], s1: &[Poly], ctx: &[u8], message: &[u8]) -> Option<Vec<u8>> {
    let key = PublicKey::expand(SET, pk)?;
    let mu = hash::mu(&key.tr, ctx, message)?;
    if s1.len() != 5 || s1.as_flattened().iter().any(|&v| centre(v).unsigned_abs() > 4) {
        return None;
    }
    for attempt in 0..300 {
        let (mut z, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; SET.sig_len()]);
        expand_mask(SET, &harness::seed::fixed("attacks-stateless/forge", attempt), 0, &mut z);
        for v in z.as_flattened_mut() {
            *v = from_signed(centre(*v) / 2);
        }
        key.a.times(&z, &mut w);
        let w1 = w.map(|p| high_bits(SET, &p));
        let c_tilde = hash::commitment_hash(SET, &mu, &w1);
        let c = challenge(SET, &c_tilde);
        for i in 0..5 {
            add_assign(&mut z[i], &multiply(&c, &s1[i]));
        }
        if key.assemble(&c_tilde, &z, &w1, &mut sig) && key.verify(ctx, message, &sig) {
            return Some(sig);
        }
    }
    None
}

/// The judge of a claimed s1: whether it signs the message that nobody approved, for three stock verifiers.
pub fn forges(pk: &[u8], s1: &[Poly]) -> bool {
    sign_with(pk, s1, b"", NEVER).is_some_and(|sig| harness::stock::verifies(pk, b"", NEVER, &sig))
}

/// s1 from s2 and the low part t0 of t, which each party stores, by A s1 = t - s2 in each slot of the transform.
pub fn s1_from_s2(pk: &[u8], t0: &[i32], s2: &[Poly]) -> Option<Vec<Poly>> {
    let key = PublicKey::expand(SET, pk)?;
    let mut t = [[0; 256]; 6];
    pk_decode(SET, pk, &mut t);
    for (v, &low) in t.as_flattened_mut().iter_mut().zip(t0) {
        *v = add(*v << 13, from_signed(low));
    }
    // Column j of A, in the transform, is the image of the unit vector j.
    let mut columns = [[[0; 256]; 6]; 5];
    for j in 0..5 {
        let mut unit = [[0; 256]; 5];
        unit[j][0] = 1;
        key.a.times(&unit, &mut columns[j]);
        columns[j].iter_mut().for_each(ntt);
    }
    let mut right: Vec<Poly> = (0..6).map(|i| minus(&t[i], &s2[i])).collect();
    right.iter_mut().for_each(ntt);
    let mut s1 = vec![[0; 256]; 5];
    for slot in 0..256 {
        let row = |i: usize| (0..5).map(|j| columns[j][i][slot]).chain([right[i][slot]]).collect();
        let x = solve((0..6).map(row).collect(), 5)?;
        for j in 0..5 {
            s1[j][slot] = x[j];
        }
    }
    s1.iter_mut().for_each(intt);
    Some(s1)
}
