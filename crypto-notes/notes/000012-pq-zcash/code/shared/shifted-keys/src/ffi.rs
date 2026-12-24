//! The C interface of include/shifted_keys.h.
use crate::{signer::*, wire::*, words::*};
use std::slice::{from_raw_parts as rd, from_raw_parts_mut as wr};
unsafe fn w<const N: usize>(p: *const u8) -> [u8; N] {
    rd(p, N).try_into().unwrap()
}
unsafe fn put(o: *mut i32, x: &[[i32; 256]]) {
    if !o.is_null() {
        wr(o, 256 * x.len()).copy_from_slice(x.as_flattened())
    }
}
unsafe fn putb(o: *mut u8, x: &[u8]) {
    if !o.is_null() {
        wr(o, x.len()).copy_from_slice(x)
    }
}
#[no_mangle]
pub unsafe extern "C" fn sk_params(scheme: i32, net: u64, chain: *const u8) -> *const Params {
    Box::into_raw(Box::new(Params::new([Scheme::Tower, Scheme::Debt, Scheme::Twice][scheme as usize - 1], Chain { net, id: w(chain) })))
}
#[no_mangle]
pub unsafe extern "C" fn sk_pid(p: &Params, o: *mut u8) {
    putb(o, &p.pid)
}
#[no_mangle]
pub unsafe extern "C" fn sk_matrix(p: &Params, transformed: i32, o: *mut i32) {
    put(o, if transformed != 0 { p.a.clone() } else { p.matrix() }.as_flattened())
}
#[no_mangle]
pub unsafe extern "C" fn sk_hash(p: &Params, t: u64, words: *const u8, n: usize, o: *mut u8) {
    putb(o, &p.chain.h(t, &[rd(words, 32 * n)]))
}
#[no_mangle]
pub unsafe extern "C" fn sk_export(p: &Params, seed: *const u8, o: *mut u8) {
    putb(o, &Signer::new(w(seed), ZERO).export(p).bytes())
}
#[no_mangle]
pub unsafe extern "C" fn sk_key_word(p: &Params, ex: *const u8, o: *mut u8) -> i32 {
    let Some(e) = Export::parse(rd(ex, EXPORT)) else { return 0 };
    putb(o, &e.lk(p));
    1
}
#[no_mangle]
pub unsafe extern "C" fn sk_draw(
    p: &Params,
    ex: *const u8,
    req: *mut u8,
    len: usize,
    key: *mut u8,
    salt: *mut u8,
    h: *mut i32,
    t1: *mut i32,
    r: *mut i32,
    e: *mut i32,
) -> i32 {
    let (Some(x), Some(q)) = (Export::parse(rd(ex, EXPORT)), Request::parse(rd(req, len))) else { return 0 };
    let (q, s) = q.draw(p, &x);
    let l = Link::new(p, &x, &s);
    putb(req, &q.bytes());
    putb(key, &s.key);
    putb(salt, &l.salt);
    put(h, &l.h);
    put(t1, &l.t1);
    put(r, &l.r);
    put(e, &l.e);
    1
}
#[no_mangle]
pub unsafe extern "C" fn sk_reply(p: &Params, seed: *const u8, build: *const u8, req: *const u8, len: usize, o: *mut u8) -> usize {
    let r = Signer::new(w(seed), w(build)).reply(p, rd(req, len));
    putb(o, &r);
    r.len()
}
#[no_mangle]
pub unsafe extern "C" fn sk_kd(p: &Params, n: u8, key: *const u8, o: *mut u8) {
    putb(o, &p.kd(n, rd(key, KEY)))
}
#[no_mangle]
pub unsafe extern "C" fn sk_mu(p: &Params, kd: *const u8, phi: *const u8, n: u8, bw: *const u8, o: *mut u8) {
    putb(o, &p.mu(&w(kd), &w(phi), n, (!bw.is_null()).then(|| w(bw)).as_ref()))
}
#[no_mangle]
pub unsafe extern "C" fn sk_verify(p: &Params, key: *const u8, mu: *const u8, sig: *const u8, z: *mut i32, u: *mut i32, w1: *mut i32, c: *mut i32) -> i32 {
    let Some(x) = verify(p, rd(key, KEY), &w(mu), rd(sig, SIG)) else { return 0 };
    put(z, &x.z);
    put(u, &x.u);
    put(w1, &x.w1);
    put(c, &[x.c]);
    1
}

use crate::many as m;
#[no_mangle]
pub unsafe extern "C" fn skm_params(net: u64, chain: *const u8) -> *const m::Params {
    Box::into_raw(Box::new(m::Params::new(Chain { net, id: w(chain) })))
}
#[no_mangle]
pub unsafe extern "C" fn skm_pid(p: &m::Params, o: *mut u8) {
    putb(o, &p.pid)
}
#[no_mangle]
pub unsafe extern "C" fn skm_matrix(p: &m::Params, transformed: i32, o: *mut i32) {
    put(o, &p.a.as_flattened().iter().map(|a| if transformed != 0 { *a } else { crate::ring::intt(a) }).collect::<Vec<_>>())
}
#[no_mangle]
pub unsafe extern "C" fn skm_export(p: &m::Params, seed: *const u8, o: *mut u8) {
    putb(o, &m::Secret::new(p, &w(seed)).export(p).bytes())
}
#[no_mangle]
pub unsafe extern "C" fn skm_key_word(p: &m::Params, ex: *const u8, o: *mut u8) -> i32 {
    let Some(e) = m::Export::parse(rd(ex, m::EXPORT)) else { return 0 };
    putb(o, &e.lk(p));
    1
}
#[no_mangle]
pub unsafe extern "C" fn skm_try(
    p: &m::Params,
    ex: *const u8,
    theta: *const u8,
    ob: *const u8,
    n: u8,
    key: *mut u8,
    kd: *mut u8,
    salt: *mut u8,
    h: *mut i32,
    t1: *mut i32,
    r: *mut i32,
    e: *mut i32,
) -> i32 {
    let Some(x) = m::Export::parse(rd(ex, m::EXPORT)) else { return 0 };
    let Some(s) = m::shift(p, &x, &w(theta), &w(ob), n) else { return 0 };
    let l = m::Link::new(&x, &s);
    putb(key, &m::key_bytes(&s.t1));
    putb(kd, &s.kd);
    putb(salt, &l.salt);
    put(h, &l.h);
    put(t1, &l.t1);
    put(r, &l.r);
    put(e, &l.e);
    l.capped() as i32
}
#[no_mangle]
pub unsafe extern "C" fn skm_reply(p: &m::Params, seed: *const u8, build: *const u8, rnd: *const u8, req: *const u8, o: *mut u8) -> usize {
    let r = m::Request::parse(rd(req, 162))
        .ok_or(Refusal::Malformed)
        .and_then(|q| m::answer(p, &w(seed), &w(build), &w(rnd), &q, m::Quirk::default(), false))
        .map_or_else(|e| vec![e as u8], |r| r.0);
    putb(o, &r);
    r.len()
}
#[no_mangle]
pub unsafe extern "C" fn skm_verify(
    p: &m::Params,
    row: *const u8,
    msg: *const u8,
    n: u8,
    z0: *mut i32,
    z1: *mut i32,
    rho: *mut i32,
    w1: *mut i32,
    forms: *mut i32,
) -> i32 {
    let Some(x) = m::verify(p, rd(row, m::ROW), &w(msg), n) else { return 0 };
    put(z0, &[x.z0]);
    put(z1, &x.z1);
    put(rho, &x.rho);
    put(w1, &x.w1);
    if !forms.is_null() {
        wr(forms, 512).copy_from_slice(&m::forms(&x.z0))
    }
    1
}
