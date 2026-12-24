//! What an adversary computes from public values: parts of s1 from two signatures, and a signature from s1.
#![allow(dead_code)]

use mldsa::encode::sig_decode;
use mldsa::ring::{add_assign, centre, from_signed, intt, mul, multiply, ntt, reduce_signed, sub_assign};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{Poly, PublicKey, Q, Set, Xof, hash};

const SET: Set = Set::MlDsa65;
/// The bound on the coefficients of s1.
const ETA: u32 = 4;

fn minus(a: &Poly, b: &Poly) -> Poly {
    let mut out = *a;
    sub_assign(&mut out, b);
    out
}

/// The inverse in R_q, if there is one.
fn inverse(d: &Poly) -> Option<Poly> {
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

/// The short s with d s = a + t X^e, where t is 0 or a power of two with a sign. u is the inverse of d.
fn short(a: &Poly, u: &Poly) -> Option<Poly> {
    let x = multiply(a, u);
    let shifts = (0..23).flat_map(|bit| [1i64 << bit, -(1i64 << bit)]);
    for t in [0].into_iter().chain(shifts) {
        for e in 0..if t == 0 { 1 } else { 256 } {
            let turned = |j: usize| if j >= e { i64::from(u[j - e]) } else { -i64::from(u[256 + j - e]) };
            let at = |j: usize| reduce_signed(i64::from(x[j]) + t * turned(j));
            if (0..256).all(|j| centre(at(j)).unsigned_abs() <= ETA) {
                return Some(std::array::from_fn(at));
            }
        }
    }
    None
}

/// The parts of s1 that two signatures show. z - z' = (c - c') s1 + y - y', so a part shows if its two nonces are
/// equal, or differ in one bit of one coefficient.
pub fn parts(a: &[u8], b: &[u8]) -> [Option<Poly>; 5] {
    let (mut z, mut z2, mut h) = ([[0; 256]; 5], [[0; 256]; 5], [[false; 256]; 6]);
    if !sig_decode(SET, a, &mut z, &mut h) || !sig_decode(SET, b, &mut z2, &mut h) {
        return [None; 5];
    }
    let Some(u) = inverse(&minus(&challenge(SET, a), &challenge(SET, b))) else {
        return [None; 5];
    };
    std::array::from_fn(|i| short(&minus(&z[i], &z2[i]), &u))
}

/// All of s1, if each part is known.
pub fn whole(parts: [Option<Poly>; 5]) -> Option<[Poly; 5]> {
    parts.iter().all(Option::is_some).then(|| parts.map(Option::unwrap))
}

/// Signs under the empty context from s1 and the public key alone, with hints made from public values.
pub fn forge(pk: &[u8], s1: &[Poly; 5], message: &[u8]) -> Option<Vec<u8>> {
    let key = PublicKey::expand(SET, pk)?;
    let mu = hash::mu(&key.tr, b"", message)?;
    for attempt in 0..300u32 {
        let (mut z, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; SET.sig_len()]);
        expand_mask(SET, &Xof::shake256().with(&mu).with(&attempt.to_le_bytes()).digest64(), 0, &mut z);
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
        if key.assemble(&c_tilde, &z, &w1, &mut sig) {
            return Some(sig);
        }
    }
    None
}
