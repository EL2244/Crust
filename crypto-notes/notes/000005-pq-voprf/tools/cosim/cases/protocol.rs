//! Whole runs, with small proof domains and little grinding.
use crate::cosim::util::*;
use crate::params::Suite;
use crate::params::HW;
use crate::params_ctx::{Ctx, Error};
use crate::xof::shake256;
use crate::{client, keygen, server, suites};
use alloc::vec::Vec;

fn note(b: &[u8], out: &mut Vec<u64>) {
    let mut h = alloc::vec![0u8; 16];
    shake256(b, &mut h);
    out.push(b.len() as u64);
    out.extend_from_slice(&widen(&h));
}

fn flip(b: &[u8], at: u64) -> Vec<u8> {
    let mut r = b.to_vec();
    r[(at % b.len() as u64) as usize] ^= 1;
    r
}

fn inputs(n: usize, seed: u64) -> Vec<Vec<u8>> {
    let mut r = Vec::new();
    let mut i = 0;
    while i < n {
        r.push(bytes(seed.wrapping_add(2 * i as u64), 3));
        i += 1;
    }
    r
}

fn exchange(cx: &Ctx, pk: &[u8], sk: &[u8], x: &[u64; 16], out: &mut Vec<u64>) -> Result<(), Error> {
    let Ok(key) = keygen::validate(cx, pk) else { return Err(Error::InvalidKey) };
    let Ok(short) = keygen::shorten(cx, pk) else { return Err(Error::InvalidKey) };
    let Ok(again) = keygen::load_short(cx, &short) else { return Err(Error::InvalidKey) };
    out.extend_from_slice(&again.kid);
    let Ok(srv) = server::load_sk(cx, sk) else { return Err(Error::InvalidKey) };
    let Ok(ek) = server::load_ek(cx, &server::put_ek(cx, &srv.ek)) else { return Err(Error::InvalidKey) };
    let info = bytes(x[1], 3 * (cx.s.tau - 1));
    let inp = inputs(cx.s.n_main, x[2]);
    let Ok(direct) = server::evaluate(cx, &ek, &info, &inp[0]) else { return Err(Error::InvalidInput) };
    out.extend_from_slice(&direct);
    let Ok((req, st)) = client::blind(cx, &key, &info, inp, &[x[3]; HW]) else { return Err(Error::Blind) };
    note(&req, out);
    let Ok(resp) = server::blind_evaluate(cx, &srv, &info, &req) else { return Err(Error::InvalidRequest) };
    note(&resp, out);
    let Ok(y) = client::finalize(cx, &st, &resp) else { return Err(Error::Verify) };
    out.extend_from_slice(&y[0]);
    out.push(keygen::validate(cx, &flip(pk, x[4])).is_ok() as u64);
    out.push(server::blind_evaluate(cx, &srv, &info, &flip(&req, x[5])).is_ok() as u64);
    out.push(server::blind_evaluate(cx, &srv, &info, &req[1..]).is_ok() as u64);
    out.push(client::finalize(cx, &st, &flip(&resp, x[6])).is_ok() as u64);
    out.push(client::finalize(cx, &st, &flip(&resp, resp.len() as u64 - 1)).is_ok() as u64);
    Ok(())
}

fn run(s: &Suite, x: &[u64; 16]) -> Vec<u64> {
    let mut s = *s;
    s.client.log_d = 10;
    s.client.grind = 3;
    s.pk.log_d = 10;
    s.pk.grind = 3;
    full(&s, x)
}

fn full(s: &Suite, x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(s);
    let mut out = Vec::new();
    let Ok((pk, sk)) = keygen::generate(&cx, &[x[0]; HW]) else { panic!() };
    note(&pk, &mut out);
    let Ok(()) = exchange(&cx, &pk, &sk, x, &mut out) else { panic!() };
    out
}

/// runs: 3
pub fn fast_p192t(x: &[u64; 16]) -> Vec<u64> {
    run(&suites::P192T, x)
}

/// runs: 3
pub fn fast_v192(x: &[u64; 16]) -> Vec<u64> {
    run(&suites::V192, x)
}

/// runs: 3
pub fn fast_v192t(x: &[u64; 16]) -> Vec<u64> {
    run(&suites::V192T, x)
}

/// runs: 3
pub fn fast_b192(x: &[u64; 16]) -> Vec<u64> {
    run(&suites::B192, x)
}

/// runs: 1
pub fn fast_p192t_full_size(x: &[u64; 16]) -> Vec<u64> {
    full(&suites::P192T, x)
}
