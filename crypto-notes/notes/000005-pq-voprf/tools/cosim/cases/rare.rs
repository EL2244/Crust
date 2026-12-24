//! Refusals and restarts, on small suites. Ids from 0x80 on select the hash faults of tools/cosim/wrap/core/keccak.rs.
use crate::client::{self, State};
use crate::cosim::util::*;
use crate::keygen::{self, Key};
use crate::nizk_a::layout;
use crate::params::Suite;
use crate::params::{HW, SK_BYTES};
use crate::params_ctx::{Ctx, Error};
use crate::server::{self, EvalKey, ServerKey};
use crate::xof::{shake256, Digest};
use crate::{phash, suites, wire};
use alloc::vec::Vec;

fn toy(tagged: bool, fault: u64) -> Suite {
    suites::toy(0x80 + 16 * tagged as u8 + fault as u8)
}

fn code(e: Error) -> u64 {
    match e {
        Error::Deserialize => 1,
        Error::InvalidKey => 2,
        Error::InvalidInput => 3,
        Error::InvalidRequest => 4,
        Error::Verify => 5,
        Error::Blind => 6,
        Error::KeyGen => 7,
    }
}

fn note(b: &[u8], out: &mut Vec<u64>) {
    let mut h = alloc::vec![0u8; 16];
    shake256(b, &mut h);
    out.push(b.len() as u64);
    out.extend_from_slice(&widen(&h));
}

fn bytes_or(r: Result<Vec<u8>, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(b) => note(&b, out),
        Err(e) => out.push(code(e)),
    }
}

fn digest_or(r: Result<Digest, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(d) => out.extend_from_slice(&d),
        Err(e) => out.push(code(e)),
    }
}

fn key_or(r: Result<Key, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(k) => out.extend_from_slice(&k.kid),
        Err(e) => out.push(code(e)),
    }
}

fn server_or(r: Result<ServerKey, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(k) => out.extend_from_slice(&k.st),
        Err(e) => out.push(code(e)),
    }
}

fn ek_or(r: Result<EvalKey, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(k) => out.extend_from_slice(&k.kid),
        Err(e) => out.push(code(e)),
    }
}

fn request_or(r: Result<(Vec<u8>, State), Error>, out: &mut Vec<u64>) {
    match r {
        Ok((req, _)) => note(&req, out),
        Err(e) => out.push(code(e)),
    }
}

fn outputs_or(r: Result<Vec<Digest>, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(y) => out.extend_from_slice(&y[0]),
        Err(e) => out.push(code(e)),
    }
}

fn one(b: Vec<u8>) -> Vec<Vec<u8>> {
    let mut r = Vec::new();
    r.push(b);
    r
}

/// b with byte at set to v.
fn with(b: &[u8], at: usize, v: u8) -> Vec<u8> {
    let mut r = b.to_vec();
    r[at] = v;
    r
}

/// b with all bits of the word at byte at set.
fn ones(b: &[u8], at: usize) -> Vec<u8> {
    let mut r = b.to_vec();
    r[at..at + 8].fill(0xff);
    r
}

fn keys(cx: &Ctx, seed: u64) -> (Vec<u8>, Vec<u8>) {
    let Ok(k) = keygen::generate(cx, &[seed; HW]) else { panic!() };
    k
}

fn server_key(cx: &Ctx, sk: &[u8]) -> ServerKey {
    let Ok(k) = server::load_sk(cx, sk) else { panic!() };
    k
}

fn request(cx: &Ctx, key: &Key, info: &[u8], seed: u64) -> (Vec<u8>, State) {
    let Ok(r) = client::blind(cx, key, info, one(bytes(seed, 3)), &[seed; HW]) else { panic!() };
    r
}

/// Every party under one of the faults 1 to 12 and 14, given the honest messages of a run without faults.
/// runs: 13, counted
pub fn faults(x: &[u64; 16]) -> Vec<u64> {
    let f = if x[0] < 12 { x[0] + 1 } else { 14 };
    let cx = Ctx::new(&toy(false, 0));
    let (pk, sk) = keys(&cx, x[1]);
    let srv = server_key(&cx, &sk);
    let (req, _) = request(&cx, &srv.key, &[], x[2]);
    let cf = Ctx::new(&toy(false, f));
    let mut out = Vec::new();
    match keygen::generate(&cf, &[x[1]; HW]) {
        Ok((p, _)) => note(&p, &mut out),
        Err(e) => out.push(code(e)),
    }
    key_or(keygen::validate(&cf, &with(&pk, 1, cf.s.id)), &mut out);
    server_or(server::load_sk(&cf, &with(&sk, 1, cf.s.id)), &mut out);
    bytes_or(server::blind_evaluate(&cf, &srv, &[], &req), &mut out);
    digest_or(server::evaluate(&cf, &srv.ek, &[], &[1]), &mut out);
    match client::blind(&cf, &srv.key, &[], one(bytes(x[3], 2)), &[x[4]; HW]) {
        Ok((r, st)) => {
            note(&r, &mut out);
            let Ok(resp) = server::blind_evaluate(&cf, &srv, &[], &r) else { panic!() };
            outputs_or(client::finalize(&cf, &st, &resp), &mut out);
        }
        Err(e) => out.push(code(e)),
    }
    out
}

/// Grinding that fails.
/// runs: 1
pub fn no_nonce(x: &[u64; 16]) -> Vec<u64> {
    let mut s = toy(false, 0);
    s.client.grind = 63;
    let cx = Ctx::new(&s);
    let mut r = Vec::new();
    r.push(crate::nizk_decs::finish(&cx.rg.zq, &cx.pa.decs, &[x[0]; HW], &[], &[], Vec::new()).is_some() as u64);
    r
}

/// One bound of the suite set to zero, for the prover and for the verifier.
/// runs: 8, counted
pub fn bounds(x: &[u64; 16]) -> Vec<u64> {
    let mut s = toy(true, 0);
    let cx = Ctx::new(&s);
    let (pk, sk) = keys(&cx, x[1]);
    let srv = server_key(&cx, &sk);
    let info = bytes(x[2], 2);
    let (req, _) = request(&cx, &srv.key, &info, x[3]);
    match x[0] {
        0 => s.t1_sq = 0,
        1 => s.t2_sq = 0,
        2 => s.b_sq = 0,
        3 => s.w_sq = 0,
        4 => s.lc_sq = 0,
        5 => s.fh_sq = 0,
        6 => s.pk.groups[1].f2 = 0,
        _ => s.pk.tg2 = 0,
    }
    let cb = Ctx::new(&s);
    let mut out = Vec::new();
    match keygen::generate(&cb, &[x[1]; HW]) {
        Ok((p, _)) => note(&p, &mut out),
        Err(e) => out.push(code(e)),
    }
    key_or(keygen::validate(&cb, &pk), &mut out);
    server_or(server::load_sk(&cb, &sk), &mut out);
    bytes_or(server::blind_evaluate(&cb, &srv, &info, &req), &mut out);
    digest_or(server::evaluate(&cb, &srv.ek, &info, &[1]), &mut out);
    request_or(client::blind(&cb, &srv.key, &info, one(bytes(x[4], 2)), &[x[5]; HW]), &mut out);
    out
}

/// Each word of the key and of the request set to all ones in turn, and each cut short.
/// runs: 8, counted
pub fn fast_words(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(x[0] % 2 == 1, 0));
    let (pk, sk) = keys(&cx, x[1]);
    let srv = server_key(&cx, &sk);
    let info = bytes(x[2], (x[0] % 2) as usize);
    let (req, _) = request(&cx, &srv.key, &info, x[3]);
    let mut out = Vec::new();
    let mut i = (x[0] / 2) as usize;
    while 8 * i + 10 <= pk.len() {
        key_or(keygen::validate(&cx, &ones(&pk, 2 + 8 * i)), &mut out);
        key_or(keygen::validate(&cx, &pk[..2 + 8 * i]), &mut out);
        i += 4;
    }
    let mut j = (x[0] / 2) as usize;
    while 8 * j + 8 <= req.len() {
        bytes_or(server::blind_evaluate(&cx, &srv, &info, &ones(&req, 8 * j)), &mut out);
        bytes_or(server::blind_evaluate(&cx, &srv, &info, &req[..8 * j]), &mut out);
        j += 4;
    }
    out.push(layout(&cx.rg.zq, &cx.pa).sibs as u64);
    out
}

/// A word at a boundary between sections of the key and of the request set to all ones, both cut short there, and the request
/// without its first byte.
/// runs: 11, counted
pub fn sections(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(false, 0));
    let (pk, sk) = keys(&cx, x[1]);
    let srv = server_key(&cx, &sk);
    let (req, _) = request(&cx, &srv.key, &[], x[2]);
    let (l, ct, nb) = (layout(&cx.rg.zq, &cx.pa), wire::ct_words(&cx), wire::body_words(&cx));
    let k = x[0] as usize;
    let i = [0, HW, HW + (nb - HW) / 3, HW + (nb - HW) / 3 * 2, nb, nb + HW, nb + HW + 34, nb + HW + 36, nb + HW + 37, nb + HW + 133, nb + HW + 134][k];
    let j = [0, ct - 1, ct, ct + HW, ct + l.z2 - 1, ct + l.s - 1, ct + l.s, ct + l.v, ct + l.nonce, ct + l.nonce + 1, ct + l.sibs][k];
    let mut out = Vec::new();
    key_or(keygen::validate(&cx, &ones(&pk, 2 + 8 * i)), &mut out);
    key_or(keygen::validate(&cx, &pk[..2 + 8 * i]), &mut out);
    bytes_or(server::blind_evaluate(&cx, &srv, &[], &ones(&req, 8 * j)), &mut out);
    bytes_or(server::blind_evaluate(&cx, &srv, &[], &req[..8 * j]), &mut out);
    bytes_or(server::blind_evaluate(&cx, &srv, &[], &req[1..]), &mut out);
    out
}

/// A session of the small verifiable and batch suites.
/// runs: 2, counted
pub fn checked(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&suites::toy(14 + x[0] as u8));
    let (pk, sk) = keys(&cx, x[1]);
    let srv = server_key(&cx, &sk);
    let inputs = alloc::vec![bytes(x[2], 3); cx.s.n_main];
    let Ok((req, st)) = client::blind(&cx, &srv.key, &[], inputs, &[x[3]; HW]) else { panic!() };
    let Ok(resp) = server::blind_evaluate(&cx, &srv, &[], &req) else { panic!() };
    let mut out = Vec::new();
    key_or(keygen::validate(&cx, &pk), &mut out);
    outputs_or(client::finalize(&cx, &st, &resp), &mut out);
    outputs_or(client::finalize(&cx, &st, &with(&resp, 0, !resp[0])), &mut out);
    outputs_or(client::finalize(&cx, &st, &with(&resp, resp.len() - 1, !resp[resp.len() - 1])), &mut out);
    out
}

/// Malformed keys, inputs, tags and responses.
/// runs: 2, counted
pub fn malformed(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(x[0] == 1, 0));
    let (pk, sk) = keys(&cx, x[1]);
    let mut srv = server_key(&cx, &sk);
    let info = bytes(x[2], x[0] as usize);
    let long = alloc::vec![7u8; 65535];
    let mut out = Vec::new();
    key_or(keygen::validate(&cx, &pk[..1]), &mut out);
    key_or(keygen::validate(&cx, &with(&pk, 0, 2)), &mut out);
    key_or(keygen::validate(&cx, &with(&pk, 1, 1)), &mut out);
    key_or(keygen::validate(&cx, &pk[..pk.len() - 1]), &mut out);
    bytes_or(keygen::shorten(&cx, &pk[..9]), &mut out);
    key_or(keygen::load_short(&cx, &pk[..9]), &mut out);
    key_or(keygen::load_short(&cx, &pk), &mut out);
    server_or(server::load_sk(&cx, &sk[1..]), &mut out);
    server_or(server::load_sk(&cx, &with(&sk, 1, 1)), &mut out);
    server_or(server::load_sk(&cx, &with(&sk, SK_BYTES - 1, !sk[SK_BYTES - 1])), &mut out);
    let ek = server::put_ek(&cx, &srv.ek);
    ek_or(server::load_ek(&cx, &ek[1..]), &mut out);
    ek_or(server::load_ek(&cx, &with(&ek, 0, 0)), &mut out);
    ek_or(server::load_ek(&cx, &ones(&ek, ek.len() - 8)), &mut out);
    digest_or(server::evaluate(&cx, &srv.ek, &long, &[1]), &mut out);
    digest_or(server::evaluate(&cx, &srv.ek, &info, &long), &mut out);
    digest_or(server::evaluate(&cx, &srv.ek, &info, &long[1..]), &mut out);
    request_or(client::blind(&cx, &srv.key, &info, Vec::new(), &[x[3]; HW]), &mut out);
    request_or(client::blind(&cx, &srv.key, &long, one(Vec::new()), &[x[3]; HW]), &mut out);
    request_or(client::blind(&cx, &srv.key, &info, one(long.clone()), &[x[3]; HW]), &mut out);
    let (req, st) = request(&cx, &srv.key, &info, x[3]);
    bytes_or(server::blind_evaluate(&cx, &srv, &long, &req), &mut out);
    let Ok(resp) = server::blind_evaluate(&cx, &srv, &info, &req) else { panic!() };
    outputs_or(client::finalize(&cx, &st, &resp[1..]), &mut out);
    outputs_or(client::finalize(&cx, &st, &ones(&resp, resp.len() - 8)), &mut out);
    outputs_or(client::finalize(&cx, &st, &resp), &mut out);
    out.push(wire::response_len(&cx) as u64);
    // A key under which the input evaluates at zero.
    let Ok(p) = phash::point(&cx, &srv.ek.kid, &info, &[1]) else { panic!() };
    srv.ek.k = alloc::vec![cx.fc.zero(); 2];
    srv.ek.k[0] = cx.fc.neg(&p);
    digest_or(server::evaluate(&cx, &srv.ek, &info, &[1]), &mut out);
    out.push((Error::Blind == Error::Blind.clone()) as u64);
    out
}
