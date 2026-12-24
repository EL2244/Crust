//! Key generation and validation (SPEC.md 9.1, 9.2).

use crate::params_ctx::{embed, Ctx, Error, F};
use crate::linalg::{matmul, norm_sq_q, to_ntt, transpose};
use crate::nizk::{key_matrix, params_pk, pk_prove};
use crate::nizk_pk::{verify_pk, PkStmt};
use crate::nizk_vec::cut;
use crate::pack::{bytes_to_words, words_to_bytes};
use crate::params::{FP_WORDS, HW, MAX_KEYGEN_ATTEMPTS};
use crate::phash::{coins, gaussians, key_id, proof_digest};
use crate::sample::cbd2;
use crate::suites::COS_T;
use crate::tags::{tag, KEYGEN_SEED, N_INIT, RHO, SYS_PK, X_A, X_GUARD, X_KEY, X_PRF_KEY};
use crate::transcript::uniform_fill;
use crate::wire::{body_words, digest_at, get_body, header, header_ok, put_body, Body};
use crate::xof::{hash, hash2, Digest, Stream};
use alloc::vec::Vec;
use sylvanite_ct::{barrier64, public64, public_slice};

/// A public key, expanded. All matrices are on values.
pub struct Key {
    pub kid: Digest,
    pub a: Vec<u64>,
    pub body: Body,
    /// The matrix of the client's relation.
    pub mx: Vec<Vec<Vec<u64>>>,
}

/// The secrets of one KeyGen attempt, on values, with the matrices that they define.
pub struct Draw {
    pub a: Vec<u64>,
    pub body: Body,
    /// S^T and E^T.
    pub st: Vec<u64>,
    pub et: Vec<u64>,
    /// P_r | P_u | P_v | k~.
    pub wit: Vec<u64>,
    pub k: Vec<F>,
}

fn a_entry(cx: &Ctx, rho: &Digest, i: usize) -> Option<Vec<u64>> {
    let mut x = Stream::new(tag(cx.s.id, X_A, 0), rho, i as u64);
    let mut out = alloc::vec![0u64; cx.s.deg];
    if uniform_fill(&mut x, cx.s.q, cx.rg.zq.bits, &mut out) { Some(out) } else { None }
}

/// The matrix A.
pub fn expand_a(cx: &Ctx, rho: &Digest) -> Option<Vec<u64>> {
    let n = cx.a_entries();
    let mut out = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while i < n {
        match a_entry(cx, rho, i) {
            Some(x) => {
                out.extend_from_slice(&x);
                i += 1;
            }
            None => {
                ok = false;
                i = n;
            }
        }
    }
    if ok { Some(out) } else { None }
}

/// count ring elements with CBD(2) coefficients, on values.
fn small(cx: &Ctx, sigma: &Digest, sid: u64, count: usize) -> Vec<u64> {
    let n = count * cx.s.deg;
    let c = coins(cx, X_KEY, sigma, sid, (n + 15) / 16);
    let mut a = alloc::vec![0i64; n];
    cbd2(&c, &mut a);
    to_ntt(&cx.rg, &a)
}

fn prf_keys(cx: &Ctx, sigma: &Digest) -> Vec<F> {
    let mut k = Vec::new();
    let mut b = 0;
    while b < cx.s.tau {
        k.push(cx.fc.from_wide(&coins(cx, X_PRF_KEY, sigma, b as u64, FP_WORDS)));
        b += 1;
    }
    k
}

/// The lifts of the keys in R_q, on values.
pub fn lifts(cx: &Ctx, k: &[F]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut b = 0;
    while b < k.len() {
        out.extend_from_slice(&embed(&cx.rg, cx.s.s, &cx.sl.round_lift(&cx.fc, &k[b])));
        b += 1;
    }
    out
}

/// The m x tau m matrix with x_b at the positions (i, b m + i).
pub fn diagonal(cx: &Ctx, x: &[u64]) -> Vec<u64> {
    let deg = cx.s.deg;
    let m = cx.s.m;
    let tm = cx.s.tau * m;
    let zero = alloc::vec![0u64; deg];
    let mut out = Vec::new();
    let mut e = 0;
    while e < m * tm {
        let j = e % tm;
        if j % m == e / tm {
            let o = j / m * deg;
            out.extend_from_slice(&x[o..o + deg]);
        } else {
            out.extend_from_slice(&zero);
        }
        e += 1;
    }
    out
}

/// The seed of attempt a.
pub fn attempt_seed(cx: &Ctx, seed: &Digest, a: u32) -> Digest {
    hash2(tag(cx.s.id, KEYGEN_SEED, a), seed, &cx.s.pd)
}

/// Steps 1 to 3 of KeyGen.
pub fn draw(cx: &Ctx, sigma: &Digest) -> Option<Draw> {
    let rg = &cx.rg;
    let deg = cx.s.deg;
    let n = cx.s.n;
    let m = cx.s.m;
    let tm = cx.s.tau * m;
    let rho = hash(tag(cx.s.id, RHO, 0), sigma);
    // rho, B, U and V are published, or discarded with the attempt.
    public_slice(&rho);
    let Some(a) = expand_a(cx, &rho) else { return None };
    let s = small(cx, sigma, 0, n * m);
    let e = small(cx, sigma, 1, n * m);
    let pr = small(cx, sigma, 2, n * tm);
    let pu = small(cx, sigma, 3, n * tm);
    let pv = small(cx, sigma, 4, m * tm);
    let k = prf_keys(cx, sigma);
    let kt = lifts(cx, &k);
    let mut b = matmul(rg, &a, n, n, &s, m);
    rg.zq.vadd(&mut b, &e);
    let mut u = matmul(rg, &transpose(deg, &a, n, n), n, n, &pr, tm);
    rg.zq.vadd(&mut u, &pu);
    let mut v = matmul(rg, &transpose(deg, &b, n, m), m, n, &pr, tm);
    rg.zq.vadd(&mut v, &pv);
    rg.zq.vadd(&mut v, &diagonal(cx, &rg.scale(&cx.tinv, &kt)));
    public_slice(&b);
    public_slice(&u);
    public_slice(&v);
    let mut wit = pr;
    wit.extend_from_slice(&pu);
    wit.extend_from_slice(&pv);
    wit.extend_from_slice(&kt);
    let st = transpose(deg, &s, n, m);
    let et = transpose(deg, &e, n, m);
    Some(Draw { a, body: Body { rho, b, u, v }, st, et, wit, k })
}

/// The coefficients of t x, for x on values.
fn times_t(cx: &Ctx, x: &[u64]) -> Vec<u64> {
    let mut y = cx.rg.scale(&cx.th, x);
    cx.rg.intt_vec(&mut y);
    y
}

/// 1 if x > bound, else 0, for x < 2^127.
fn exceeds(x: u128, bound: u128) -> u64 {
    let borrow = (bound.wrapping_sub(x) >> 127) as u64;
    let top = (bound >> 127) as u64;
    barrier64(borrow * (1 - top))
}

/// Condition (K2). G' is computed as t (V - S^T U).
pub fn k2(cx: &Ctx, d: &Draw) -> bool {
    let z = &cx.rg.zq;
    let tm = cx.s.tau * cx.s.m;
    let mut x = d.body.v.clone();
    z.vsub(&mut x, &matmul(&cx.rg, &d.st, cx.s.m, cx.s.n, &d.body.u, tm));
    let g = times_t(cx, &x);
    let te = times_t(cx, &d.et);
    let ts = times_t(cx, &d.st);
    let ln = cx.len_n();
    let lg = cx.len_beta();
    let l2 = (cx.s.weight as u128) * (cx.s.weight as u128);
    let mut bad = 0;
    let mut i = 0;
    while i < cx.s.m {
        let y = norm_sq_q(z, &te, i * ln, (i + 1) * ln) + norm_sq_q(z, &ts, i * ln, (i + 1) * ln);
        bad |= exceeds(l2 * y + norm_sq_q(z, &g, i * lg, (i + 1) * lg), cx.s.lc_sq);
        i += 1;
    }
    // A restart decision.
    public64(bad) == 0
}

/// The matrices cut into ring elements, as the proof systems take them.
pub fn cut_key(cx: &Ctx, a: &[u64], x: &Body) -> PkStmt {
    let s = &cx.s;
    let tm = s.tau * s.m;
    PkStmt {
        a: cut(a, 0, s.n * s.n, s.deg),
        b: cut(&x.b, 0, s.n * s.m, s.deg),
        u: cut(&x.u, 0, s.n * tm, s.deg),
        v: cut(&x.v, 0, s.m * tm, s.deg),
        tinv: cx.tinv.clone(),
    }
}

/// The expanded key for A, a body and its id.
pub fn expand_key(cx: &Ctx, kid: &Digest, a: Vec<u64>, body: Body) -> Key {
    let st = cut_key(cx, &a, &body);
    let mx = key_matrix(&cx.rg.zq, &cx.pa.shape, &st, &cx.th);
    Key { kid: *kid, a, body, mx }
}

/// Steps 4 and 5 of KeyGen: the key proof, or None to restart. w is the encoded body.
fn prove_key(cx: &Ctx, sigma: &Digest, d: &Draw, w: &[u64]) -> Option<Vec<u64>> {
    if !k2(cx, d) {
        return None;
    }
    let z = &cx.rg.zq;
    let y = z.vfrom_i64(&gaussians(cx, &cx.s.pk.lad_g, X_GUARD, sigma, 0, cx.s.pk.jg));
    let st = cut_key(cx, &d.a, &d.body);
    let xs = cut(&d.wit, 0, d.wit.len() / cx.s.deg, cx.s.deg);
    let h0 = hash2(tag(cx.s.id, SYS_PK | N_INIT, 0), &cx.s.pd, w);
    pk_prove(z, &cx.rg.ntt, &params_pk(&cx.s, z, &COS_T), &st, &h0, &xs, &y, sigma)
}

/// One attempt: the encodings pk and sk.
pub fn attempt(cx: &Ctx, seed: &Digest, a: u32) -> Option<(Vec<u8>, Vec<u8>)> {
    let sigma = attempt_seed(cx, seed, a);
    let Some(d) = draw(cx, &sigma) else { return None };
    let w = put_body(cx, &d.body);
    let Some(pf) = prove_key(cx, &sigma, &d, &w) else { return None };
    let mut pk = header(cx);
    words_to_bytes(&w, &mut pk);
    words_to_bytes(&pf, &mut pk);
    let mut sk = header(cx);
    words_to_bytes(seed, &mut sk);
    sk.push(a as u8);
    let dp = proof_digest(cx, &pf);
    words_to_bytes(&dp, &mut sk);
    words_to_bytes(&key_id(cx, &w, &dp), &mut sk);
    Some((pk, sk))
}

/// KeyGen: the encodings pk and sk.
pub fn generate(cx: &Ctx, seed: &Digest) -> Result<(Vec<u8>, Vec<u8>), Error> {
    let mut r = Err(Error::KeyGen);
    let mut a = 0;
    while a < MAX_KEYGEN_ATTEMPTS {
        match attempt(cx, seed, a) {
            Some(x) => {
                r = Ok(x);
                a = MAX_KEYGEN_ATTEMPTS;
            }
            None => a += 1,
        }
    }
    r
}

/// The words after the header, the body and A. None if anything is malformed.
fn parse(cx: &Ctx, pk: &[u8]) -> Option<(Vec<u64>, Body, Vec<u64>)> {
    if !header_ok(cx, pk) {
        return None;
    }
    let Some(w) = bytes_to_words(&pk[2..pk.len()]) else { return None };
    let Some(body) = get_body(cx, &w) else { return None };
    let Some(a) = expand_a(cx, &body.rho) else { return None };
    Some((w, body, a))
}

/// Checks the key proof pf for the encoded body w.
fn verify_key(cx: &Ctx, a: &[u64], body: &Body, w: &[u64], pf: &[u64]) -> bool {
    let z = &cx.rg.zq;
    let st = cut_key(cx, a, body);
    let h0 = hash2(tag(cx.s.id, SYS_PK | N_INIT, 0), &cx.s.pd, w);
    verify_pk(z, &cx.rg.ntt, &params_pk(&cx.s, z, &COS_T), &st, &h0, pf)
}

/// ValidateKey.
pub fn validate(cx: &Ctx, pk: &[u8]) -> Result<Key, Error> {
    let Some((w, body, a)) = parse(cx, pk) else { return Err(Error::InvalidKey) };
    let nb = body_words(cx);
    let pf = &w[nb..w.len()];
    if !verify_key(cx, &a, &body, &w[0..nb], pf) {
        return Err(Error::InvalidKey);
    }
    let kid = key_id(cx, &w[0..nb], &proof_digest(cx, pf));
    Ok(expand_key(cx, &kid, a, body))
}

/// The short form of a public key: the proof is replaced by its digest.
pub fn shorten(cx: &Ctx, pk: &[u8]) -> Result<Vec<u8>, Error> {
    let Some((w, _, _)) = parse(cx, pk) else { return Err(Error::InvalidKey) };
    let nb = body_words(cx);
    let mut out = header(cx);
    words_to_bytes(&w[0..nb], &mut out);
    words_to_bytes(&proof_digest(cx, &w[nb..w.len()]), &mut out);
    Ok(out)
}

/// Loads the short form. No proof is checked: the caller must trust the key id that results.
pub fn load_short(cx: &Ctx, short: &[u8]) -> Result<Key, Error> {
    let Some((w, body, a)) = parse(cx, short) else { return Err(Error::InvalidKey) };
    let nb = body_words(cx);
    if w.len() != nb + HW {
        return Err(Error::InvalidKey);
    }
    let kid = key_id(cx, &w[0..nb], &digest_at(&w[nb..nb + HW]));
    Ok(expand_key(cx, &kid, a, body))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exceeds_compares() {
        let (a, b) = (1u128 << 126, 1u128 << 127);
        for (x, bound) in [(0, 0), (1, 0), (4, 4), (4, 5), (5, 4), (5, 5), (6, 5), (0, a), (a, a), (a + 1, a), (b - 1, 0), (b - 1, b - 1), (0, b), (b - 1, b), (0, u128::MAX)] {
            assert_eq!(exceeds(x, bound), (x > bound) as u64, "{x} {bound}");
        }
    }

    #[test]
    fn streams_are_numbered_in_full() {
        let mut cx = Ctx::new(&crate::suites::P192T);
        assert_ne!(a_entry(&cx, &[1; HW], 256), a_entry(&cx, &[1; HW], 0));
        cx.s.tau = 257;
        let k = prf_keys(&cx, &[1; HW]);
        assert_eq!(cx.fc.eq(&k[256], &k[0]), 0);
    }
}
