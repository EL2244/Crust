//! The rules of clients, mirrors, issuers and origins.
use sylvanite_core::params::DIGEST_BYTES;
use crate::accept::*;
use crate::auth::Credential;
use crate::cosim::values::*;
use crate::directory::*;
use crate::error::Error;
use crate::issuer::{keys_ok, plan, reply, Answer, Plan};
use crate::message::{challenge_digest, join_requests, write_request, Token};
use crate::origin::{challenge_at, check, origin_ok, Origin};
use crate::spent::{self, Disk};
use crate::{mirror, origin};
use alloc::vec::Vec;

pub fn put_renewal(r: Result<Consistent, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(c) => put_consistent(&c, out),
        Err(e) => out.push(code(e)),
    }
}

pub fn put_mirror(r: Result<mirror::Mirror, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(m) => {
            put_directory(&m.served, out);
            out.push(m.at);
            put_entries(&m.seen, out);
            put_entries(&m.dropped, out);
        }
        Err(e) => out.push(code(e)),
    }
}

pub fn renewal(d: &[u8]) -> Vec<u64> {
    let mut s = src(d);
    let now = time(&mut s);
    let window = time(&mut s);
    let last = consistent(&mut s);
    let mut out = Vec::new();
    put_entries(&valid(&last, 0x5303, now), &mut out);
    match current(&last, 0x5303, now) {
        Some(e) => put_entry(&e, &mut out),
        None => out.push(999),
    }
    put_renewal(shipped(last.listed.clone(), window), &mut out);
    out
}

pub fn mirrored(d: &[u8]) -> Vec<u64> {
    let mut s = src(d);
    let now = time(&mut s);
    let window = time(&mut s);
    let served = directory(&mut s);
    let at = time(&mut s);
    let seen = entries(&mut s);
    let dropped = entries(&mut s);
    let mut out = Vec::new();
    put_mirror(mirror::first(served.clone(), now, window), &mut out);
    put_mirror(mirror::next(&mirror::Mirror { served, at, seen, dropped }, directory(&mut s), now, window), &mut out);
    out
}

/// Copies of the first cell.
fn more(c: &mut Config, n: usize) {
    let mut i = 0;
    while i < n {
        c.cells.push(Cell { info: c.cells[0].info.clone(), extensions: c.cells[0].extensions.clone() });
        i += 1;
    }
}

/// For k in 1 to 18, one part of the configuration made invalid: a number, a flag, a length or the cells.
fn spoil(c: &mut Config, k: u8) {
    match k {
        1 => c.kind.outputs = 2,
        2 => c.kind.tagged = !c.kind.tagged,
        3 => c.kind.key_len = 0,
        4 => c.kind.max_public_key = 0,
        5 => c.kind.min_request = 0,
        6 => c.kind.max_request = 0,
        7 => c.kind.response = 0,
        8 => c.issuer.resize(65536, 97),
        9 => c.base.resize(65536, 97),
        10 => c.request_url.resize(65536, 97),
        11 => c.key_base.resize(65536, 97),
        12 => c.period = 0,
        13 => c.batch = 0,
        14 => c.batch = 17,
        15 => c.failures = 1025,
        16 => c.cells[0].info.resize(65536, 97),
        17 => more(c, 33),
        18 => more(c, 1),
        _ => {}
    }
}

pub fn accepted(d: &[u8]) -> Vec<u64> {
    let mut s = src(d);
    let mut c = config(&mut s);
    let l = offers(&mut s);
    let name = text(&mut s);
    let mut uri = text(&mut s);
    let mut out = Vec::new();
    match choose(&c, &l, &name) {
        Ok(i) => put(&digest(&c, &c.cells[i]), &mut out),
        Err(e) => out.push(code(e)),
    }
    put(&key_url(&c, &entry(&mut s)), &mut out);
    put_result(request_url(&c, &uri), &mut out);
    uri.resize(65536, 97);
    put_result(request_url(&c, &uri), &mut out);
    spoil(&mut c, byte(&mut s) % 32);
    out.push(config_ok(&c) as u64);
    out
}

fn request(s: &mut Src, keys: &[Entry]) -> Vec<u8> {
    let v = value(s);
    let i = byte(s) as usize;
    let id = if i < keys.len() { key_id(&keys[i])[31] } else { 0 };
    let e = if known(v).tagged { extension(s) } else { Vec::new() };
    write_request(v, id, &alloc::vec![0; known(v).min_request], &e)
}

fn body(s: &mut Src, keys: &[Entry]) -> Vec<u8> {
    let a = request(s, keys);
    if bit(s) {
        return a;
    }
    let mut l = Vec::new();
    l.push(a);
    l.push(request(s, keys));
    join_requests(&l)
}

fn answers(s: &mut Src, p: &Plan) -> Vec<Answer> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < p.requests.len() {
        let b = byte(s) % 4;
        let n = p.requests[i].kind.response;
        out.push(if b < 2 { Answer::Done(alloc::vec![i as u8; n - b as usize]) } else if b == 2 { Answer::Refused } else { Answer::Broken });
        i += 1;
    }
    out
}

fn key_or(k: Option<usize>) -> u64 {
    match k {
        Some(k) => k as u64,
        None => 999,
    }
}

fn put_keys(l: &[Option<usize>], out: &mut Vec<u64>) {
    let mut i = 0;
    while i < l.len() {
        out.push(key_or(l[i]));
        i += 1;
    }
}

fn replied(s: &mut Src, mut p: Plan, out: &mut Vec<u64>) {
    out.extend_from_slice(&[p.form as u64, p.charge as u64]);
    put_keys(&p.keys, out);
    let mut a = answers(s, &p);
    match byte(s) % 8 {
        1 => a.push(Answer::Refused),
        2 => p.keys.push(None),
        3 => p.form = 0,
        _ => {}
    }
    let (status, b) = reply(&p, &a);
    out.push(status as u64);
    put(&b, out);
}

pub fn issued(d: &[u8]) -> Vec<u64> {
    let mut s = src(d);
    let keys = entries(&mut s);
    let allowed = texts(&mut s, true);
    let now = time(&mut s);
    let shape = byte(&mut s) % 3;
    let b = body(&mut s, &keys);
    let mut out = Vec::new();
    out.push(keys_ok(&keys) as u64);
    match plan(&keys, &allowed, shape, &b, now) {
        Ok(p) => replied(&mut s, p, &mut out),
        Err(e) => out.push(e as u64),
    }
    out
}

fn credential(s: &mut Src, o: &Origin, now: u64) -> Credential {
    let v = value(s);
    let i = byte(s) as usize;
    let id = if i < o.keys.len() { key_id(&o.keys[i]) } else { [0; 32] };
    let (c, _) = challenge_at(o, now, (byte(s) % 3) as u64);
    Credential { token: Token { kind: v, nonce: [1; 32], digest: challenge_digest(&c), key_id: id, auth: [2; DIGEST_BYTES] }, extensions: extension(s) }
}

pub fn redeemed(d: &[u8]) -> Vec<u64> {
    let mut s = src(d);
    let k = known(value(&mut s));
    let issuer = text(&mut s);
    let origin_info = text(&mut s);
    let keys = entries(&mut s);
    let extensions = texts(&mut s, true);
    let period = time(&mut s);
    let now = time(&mut s);
    let o = Origin { kind: k, issuer, origin_info, keys, extensions, period, secret: [3; 32] };
    let mut out = Vec::new();
    out.push(origin_ok(&o) as u64);
    match origin::offer(&o, now) {
        Ok(x) => put_offer(&x, &mut out),
        Err(e) => out.push(code(e)),
    }
    match check(&o, &credential(&mut s, &o, now), now) {
        Ok(x) => {
            out.extend_from_slice(&[x.key as u64, x.expires]);
            put(&x.info, &mut out);
            put(&x.input, &mut out);
            put(&x.auth, &mut out);
            put(&x.nonce, &mut out);
        }
        Err(e) => out.push(code(e)),
    }
    out
}

/// A disk that notes each call and fails where the bits say so.
pub struct Rigged {
    pub fails: u64,
    pub calls: Vec<u64>,
}

fn call(d: &mut Rigged, what: u64, t: u64) -> bool {
    d.calls.push(what);
    d.calls.push(t);
    d.fails >>= 1;
    d.fails % 2 == 0
}

impl Disk for Rigged {
    fn append(&mut self, expires: u64, nonce: &[u8; 32]) -> bool {
        call(self, nonce[0] as u64, expires)
    }
    fn remove(&mut self, expires: u64) -> bool {
        call(self, 1001, expires)
    }
    fn mark(&mut self, t: u64) -> bool {
        call(self, 1002, t)
    }
    fn unmark(&mut self, t: u64) -> bool {
        call(self, 1003, t)
    }
}

pub fn status(r: Result<(), Error>) -> u64 {
    match r {
        Ok(()) => 0,
        Err(e) => code(e),
    }
}

pub fn spending(d: &[u8]) -> Vec<u64> {
    let mut s = src(d);
    let mut store = spent::new([byte(&mut s); 32]);
    let mut disk = Rigged { fails: 2 * byte(&mut s) as u64, calls: Vec::new() };
    let mut out = Vec::new();
    spent::load_mark(&mut store, time(&mut s));
    out.push(spent::load_log(&mut store, time(&mut s), &[1; 70]) as u64);
    while s.p < s.d.len() {
        let nonce = [byte(&mut s); 32];
        let expires = time(&mut s);
        let now = time(&mut s);
        out.push(status(spent::insert(&mut store, &mut disk, &nonce, expires, now)));
        out.extend_from_slice(&[store.dropped, store.logs.len() as u64]);
    }
    out.extend_from_slice(&disk.calls);
    out
}
