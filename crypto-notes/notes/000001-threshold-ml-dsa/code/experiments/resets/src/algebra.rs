//! From two responses on one nonce to s1, and from s1 to a signature.
use crate::{Forgery, NEVER, source};
use mldsa::encode::sig_decode;
use mldsa::ring::{add_assign, centre, from_signed, intt, mul, multiply, norm, ntt, sub_assign};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{Poly, PublicKey, Q, Set, hash};

const SET: Set = Set::MlDsa65;
/// A quotient counts as short below this size.
const SHORT: u32 = 2000;

/// The inverse in R_q, if there is one.
pub fn inverse(d: &Poly) -> Option<Poly> {
    let mut x = *d;
    ntt(&mut x);
    for v in x.iter_mut() {
        let (mut base, mut e, mut r) = (*v, Q - 2, 1);
        if base == 0 {
            return None;
        }
        while e > 0 {
            if e & 1 == 1 {
                r = mul(r, base);
            }
            (base, e) = (mul(base, base), e >> 1);
        }
        *v = r;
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

/// Coefficient j of X^e u, for e below 512.
fn turned(u: &Poly, e: usize, j: usize) -> i64 {
    let at = (j + 512 - e) % 512;
    if at < 256 { i64::from(u[at]) } else { -i64::from(u[at - 256]) }
}

/// The short x with d x = a, or, if steered, with d x = a - X^e + X^f for some offsets e and f. u is the inverse of d.
fn short_quotient(a: &Poly, u: &Poly, steered: bool) -> Option<Poly> {
    let x = multiply(a, u);
    if norm(&x) < SHORT {
        return Some(x);
    }
    for e in 0..512 * usize::from(steered) {
        for f in 0..512 {
            let at =
                |j: usize| (i64::from(x[j]) - turned(u, e, j) + turned(u, f, j)).rem_euclid(Q.into()) as u32;
            if (0..256).all(|j| centre(at(j)).unsigned_abs() < SHORT) {
                return Some(std::array::from_fn(at));
            }
        }
    }
    None
}

/// The short s with z - z' = (c - c') s. Rime and Moulin move w away from the edges of HighBits by adding a public
/// power of X to each of the first two elements of z, so these are searched for such offsets.
pub fn from_responses(z: &[Poly; 5], c: &Poly, z2: &[Poly; 5], c2: &Poly) -> Option<[Poly; 5]> {
    let u = inverse(&minus(c, c2))?;
    let mut s = [[0; 256]; 5];
    for i in (0..5).rev() {
        s[i] = short_quotient(&minus(&z[i], &z2[i]), &u, i < 2)?;
    }
    Some(s)
}

/// The same, from two signatures.
pub fn from_signatures(a: &[u8], b: &[u8]) -> Option<[Poly; 5]> {
    let (mut z, mut z2, mut h) = ([[0; 256]; 5], [[0; 256]; 5], [[false; 256]; 6]);
    if !sig_decode(SET, a, &mut z, &mut h) || !sig_decode(SET, b, &mut z2, &mut h) {
        return None;
    }
    from_responses(&z, &challenge(SET, a), &z2, &challenge(SET, b))
}

/// Signs from s1 and the public key alone, with hints made from public values.
pub fn forge(pk: &[u8], s1: &[Poly; 5]) -> Option<Forgery> {
    let key = PublicKey::expand(SET, pk)?;
    let mu = hash::mu(&key.tr, b"", NEVER)?;
    for attempt in 0..300 {
        let (mut z, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; SET.sig_len()]);
        expand_mask(SET, &source("forge", 0, attempt), 0, &mut z);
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
        if key.assemble(&c_tilde, &z, &w1, &mut sig) && key.verify(b"", NEVER, &sig) {
            return Some(Forgery { pk: pk.to_vec(), sig });
        }
    }
    None
}
