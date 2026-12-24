//! From responses to s1, and from s1 to a signature, in both formats.
use crate::source;
use mldsa::encode::sig_decode;
use mldsa::ring::{add_assign, centre, from_signed, intt, mul, multiply, ntt, sub, sub_assign};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{Poly, PublicKey, Q, Set, hash};

/// The format of a public key, by its length.
pub fn set_of(pk: &[u8]) -> Set {
    if pk.len() == Set::MlDsa87.pk_len() { Set::MlDsa87 } else { Set::MlDsa65 }
}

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

/// (z - z') / (c - c') in R_q.
pub fn from_responses(z: &[Poly], c: &Poly, z2: &[Poly], c2: &Poly) -> Option<Vec<Poly>> {
    let u = inverse(&minus(c, c2))?;
    Some(z.iter().zip(z2).map(|(a, b)| multiply(&minus(a, b), &u)).collect())
}

/// The challenge and the response of a signature.
pub fn parts(set: Set, sig: &[u8]) -> Option<(Poly, Vec<Poly>)> {
    let p = set.params();
    let (mut z, mut h) = (vec![[0; 256]; p.l], vec![[false; 256]; p.k]);
    sig_decode(set, sig, &mut z, &mut h).then(|| (challenge(set, &sig[..p.hash]), z))
}

/// The x with d x = a in Z_m[X]/(X^256 + 1) for each a, by elimination, for a prime m below 2^31.
pub fn quotients(d: &[i64; 256], all: &[[i64; 256]], m: i64) -> Option<Vec<[i64; 256]>> {
    let power = |mut b: i64, mut e: i64| {
        let mut r = 1;
        while e > 0 {
            if e & 1 == 1 {
                r = r * b % m;
            }
            (b, e) = (b * b % m, e >> 1);
        }
        r
    };
    let entry = |i: usize, j: usize| if i >= j { d[i - j] } else { -d[256 + i - j] }.rem_euclid(m);
    let row =
        |i: usize| (0..256).map(|j| entry(i, j)).chain(all.iter().map(|a| a[i].rem_euclid(m))).collect();
    let mut rows: Vec<Vec<i64>> = (0..256).map(row).collect();
    for j in 0..256 {
        let at = (j..256).find(|&i| rows[i][j] != 0)?;
        rows.swap(j, at);
        let scale = power(rows[j][j], m - 2);
        rows[j].iter_mut().for_each(|v| *v = *v * scale % m);
        let pivot = rows[j].clone();
        for (i, r) in rows.iter_mut().enumerate() {
            let f = r[j];
            if i != j && f != 0 {
                r.iter_mut().zip(&pivot).skip(j).for_each(|(v, p)| *v = (*v - f * p).rem_euclid(m));
            }
        }
    }
    Some((0..all.len()).map(|n| std::array::from_fn(|i| rows[i][256 + n])).collect())
}

/// The solution modulo q of n equations in n unknowns, each given as its n factors and then its right side.
pub fn solve(mut rows: Vec<Vec<u32>>) -> Option<Vec<u32>> {
    let n = rows.len();
    for j in 0..n {
        let at = (j..n).find(|&i| rows[i][j] != 0)?;
        rows.swap(j, at);
        let (mut base, mut e, mut scale) = (rows[j][j], Q - 2, 1);
        while e > 0 {
            if e & 1 == 1 {
                scale = mul(scale, base);
            }
            (base, e) = (mul(base, base), e >> 1);
        }
        let (done, below) = rows.split_at_mut(j + 1);
        let pivot = &mut done[j][j..];
        pivot.iter_mut().for_each(|v| *v = mul(*v, scale));
        for r in below {
            let f = u64::from(Q - r[j]);
            let less =
                |(v, p): (&mut u32, &u32)| *v = ((u64::from(*v) + f * u64::from(*p)) % u64::from(Q)) as u32;
            r[j..].iter_mut().zip(pivot.iter()).for_each(less);
        }
    }
    let mut x = vec![0; n];
    for j in (0..n).rev() {
        x[j] = (j + 1..n).fold(rows[j][n], |r, i| sub(r, mul(rows[j][i], x[i])));
    }
    Some(x)
}

/// Signs from s1 and the public key alone, with hints made from public values. It gives nothing if none of 300
/// attempts fits the format, as for an s1 that is not short or does not fit the key.
pub fn forge(pk: &[u8], s1: &[Poly], message: &[u8]) -> Option<Vec<u8>> {
    let set = set_of(pk);
    let p = set.params();
    let key = PublicKey::expand(set, pk)?;
    let mu = hash::mu(&key.tr, b"", message)?;
    for attempt in 0..300 {
        let (mut z, mut w, mut sig) = (vec![[0; 256]; p.l], vec![[0; 256]; p.k], vec![0; set.sig_len()]);
        expand_mask(set, &source("forge", 0, attempt), 0, &mut z);
        for v in z.as_flattened_mut() {
            *v = from_signed(centre(*v) / 2);
        }
        key.a.times(&z, &mut w);
        let w1: Vec<Poly> = w.iter().map(|x| high_bits(set, x)).collect();
        let c_tilde = hash::commitment_hash(set, &mu, &w1);
        let c = challenge(set, &c_tilde[..p.hash]);
        for i in 0..p.l {
            add_assign(&mut z[i], &multiply(&c, &s1[i]));
        }
        if key.assemble(&c_tilde[..p.hash], &z, &w1, &mut sig) {
            return Some(sig);
        }
    }
    None
}
