//! The server: BlindEvaluate and Evaluate (SPEC.md 9.5, 9.7).

use crate::params::{DIGEST_BYTES, FP_BYTES, SK_BYTES};
use crate::params_ctx::{Ctx, Error, F};
use crate::keygen::{attempt_seed, draw, expand_key, k2, Key};
use crate::linalg::ntt_of;
use crate::nizk::client_verify;
use crate::pack::{bytes_to_words, words_to_bytes};
use crate::phash::{check, key_id, output, point, statement, tweak};
use crate::wire::{ct_words, digest_at, digest_eq, get_ct, get_fps, header, header_ok, put_body, put_fp, put_fps};
use crate::xof::Digest;
use alloc::vec::Vec;
use sylvanite_ct::public64;

/// What Evaluate needs.
pub struct EvalKey {
    pub kid: Digest,
    pub k: Vec<F>,
}

pub struct ServerKey {
    pub key: Key,
    /// S^T, on values.
    pub st: Vec<u64>,
    pub ek: EvalKey,
}

/// Loads sk; checks the key id and (K2).
pub fn load_sk(cx: &Ctx, sk: &[u8]) -> Result<ServerKey, Error> {
    if sk.len() != SK_BYTES || !header_ok(cx, sk) {
        return Err(Error::Deserialize);
    }
    let a = 2 + DIGEST_BYTES;
    let b = SK_BYTES - DIGEST_BYTES;
    let Some(seed) = bytes_to_words(&sk[2..a]) else { return Err(Error::Deserialize) };
    let Some(dp) = bytes_to_words(&sk[a + 1..b]) else { return Err(Error::Deserialize) };
    let Some(kw) = bytes_to_words(&sk[b..SK_BYTES]) else { return Err(Error::Deserialize) };
    let sigma = attempt_seed(cx, &digest_at(&seed), sk[a] as u32);
    let Some(d) = draw(cx, &sigma) else { return Err(Error::Deserialize) };
    let kid = key_id(cx, &put_body(cx, &d.body), &digest_at(&dp));
    if !digest_eq(&kid, &digest_at(&kw)) || !k2(cx, &d) {
        return Err(Error::Deserialize);
    }
    Ok(ServerKey { key: expand_key(cx, &kid, d.a, d.body), st: d.st, ek: EvalKey { kid, k: d.k } })
}

pub fn put_ek(cx: &Ctx, ek: &EvalKey) -> Vec<u8> {
    let mut out = header(cx);
    words_to_bytes(&ek.kid, &mut out);
    let mut b = 0;
    while b < ek.k.len() {
        put_fp(cx, &ek.k[b], &mut out);
        b += 1;
    }
    out
}

pub fn load_ek(cx: &Ctx, ek: &[u8]) -> Result<EvalKey, Error> {
    let o = 2 + DIGEST_BYTES;
    if ek.len() != o + cx.s.tau * FP_BYTES || !header_ok(cx, ek) {
        return Err(Error::Deserialize);
    }
    let Some(kw) = bytes_to_words(&ek[2..o]) else { return Err(Error::Deserialize) };
    let Some(k) = get_fps(cx, &ek[o..ek.len()], cx.s.tau) else { return Err(Error::Deserialize) };
    Ok(EvalKey { kid: digest_at(&kw), k })
}

/// The decompressed ciphertexts of a request whose proof is valid.
pub fn verify_request(cx: &Ctx, key: &Key, info: &[u8], req: &[u8]) -> Option<(Vec<u64>, Vec<u64>)> {
    let Some(w) = bytes_to_words(req) else { return None };
    let Some((u, v)) = get_ct(cx, &w) else { return None };
    let Ok(tw) = tweak(cx, &key.kid, info) else { return None };
    let nw = ct_words(cx);
    let h0 = statement(cx, &key.kid, info, &tw, &req[0..8 * nw]);
    let pf = &w[nw..w.len()];
    let rg = &cx.rg;
    if client_verify(&rg.zq, &rg.ntt, &cx.pa, &key.mx, &cx.th, &cx.tinv, &tw.hh, &h0, &u, &v, pf) {
        Some((u, v))
    } else {
        None
    }
}

/// cent(t (v - S^T u)) for one ciphertext.
fn phase(cx: &Ctx, st: &[u64], u: &[u64], v: &[u64]) -> Vec<i64> {
    let rg = &cx.rg;
    let mut x = ntt_of(rg, v);
    rg.zq.vsub(&mut x, &rg.matvec(st, cx.s.m, cx.s.n, &ntt_of(rg, u)));
    let mut y = rg.scale(&cx.th, &x);
    rg.intt_vec(&mut y);
    rg.zq.vcentre(&y)
}

/// The phases of all ciphertexts.
fn phases(cx: &Ctx, st: &[u64], u: &[u64], v: &[u64]) -> Vec<i64> {
    let lu = cx.len_n();
    let lv = cx.len_m();
    let mut phi = Vec::new();
    let mut g = 0;
    while g < cx.s.cts {
        phi.extend_from_slice(&phase(cx, st, &u[g * lu..(g + 1) * lu], &v[g * lv..(g + 1) * lv]));
        g += 1;
    }
    phi
}

/// The slot values z.
pub fn decrypt(cx: &Ctx, st: &[u64], u: &[u64], v: &[u64]) -> Vec<F> {
    cx.slots(&phases(cx, st, u, v))
}

fn main_values(cx: &Ctx, z: &[F]) -> Vec<u8> {
    let mut out = Vec::new();
    put_fps(cx, &cx.chi_all(&z[0..cx.s.n_main]), &mut out);
    out
}

fn chunk_values(cx: &Ctx, z: &[F], out: &mut Vec<u8>) {
    put_fps(cx, &cx.chi_all(&cx.folds(z)), out);
}

/// The response to slot values z.
pub fn respond(cx: &Ctx, kid: &Digest, info: &[u8], ct: &[u8], z: &[F]) -> Vec<u8> {
    let mut y = main_values(cx, z);
    if cx.s.slots > cx.s.n_main {
        let mut yz = y.clone();
        chunk_values(cx, z, &mut yz);
        words_to_bytes(&check(cx, kid, info, ct, &yz), &mut y);
    }
    y
}

/// BlindEvaluate.
pub fn blind_evaluate(cx: &Ctx, sk: &ServerKey, info: &[u8], req: &[u8]) -> Result<Vec<u8>, Error> {
    let Some((u, v)) = verify_request(cx, &sk.key, info, req) else { return Err(Error::InvalidRequest) };
    let z = decrypt(cx, &sk.st, &u, &v);
    Ok(respond(cx, &sk.key.kid, info, &req[0..8 * ct_words(cx)], &z))
}

/// Evaluate.
pub fn evaluate(cx: &Ctx, ek: &EvalKey, info: &[u8], input: &[u8]) -> Result<Digest, Error> {
    let Ok(tw) = tweak(cx, &ek.kid, info) else { return Err(Error::InvalidInput) };
    let Ok(x) = point(cx, &ek.kid, info, input) else { return Err(Error::InvalidInput) };
    let mut z = cx.fc.add(&ek.k[0], &x);
    if cx.s.tau == 2 {
        z = cx.fc.add(&z, &cx.fc.mul(&tw.h, &ek.k[1]));
    }
    // The verdict is returned to the caller.
    if public64(cx.fc.is_zero(&z)) == 1 {
        return Err(Error::InvalidInput);
    }
    Ok(output(cx, &ek.kid, info, input, &cx.chi(&z)))
}
