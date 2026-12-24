//! Values made from a byte string, and values written out as words.
use sylvanite_core::params::REF_LEN;
use crate::accept::{Cell, Config};
use crate::auth::{Credential, Offer};
use crate::directory::{Consistent, Directory, Entry};
use crate::error::Error;
use crate::kind::{kind, Kind};
use crate::message::{Challenge, Token};
use alloc::vec::Vec;

pub const DAY: u64 = 86400;

pub struct Src {
    pub d: Vec<u8>,
    pub p: usize,
}

pub fn src(d: &[u8]) -> Src {
    Src { d: d.to_vec(), p: 0 }
}

/// The next byte, or 0 at the end.
pub fn byte(s: &mut Src) -> u8 {
    if s.p < s.d.len() {
        s.p += 1;
        s.d[s.p - 1]
    } else {
        0
    }
}

pub fn bit(s: &mut Src) -> bool {
    byte(s) % 2 == 1
}

/// Half days, and a few extreme values.
pub fn time(s: &mut Src) -> u64 {
    let b = byte(s) as u64;
    if b < 240 {
        b * (DAY / 2)
    } else if b < 248 {
        crate::directory::HORIZON + (b - 240) * 20 * DAY
    } else if b < 252 {
        b - 248
    } else {
        u64::MAX - (b - 252) * DAY
    }
}

const TYPES: [u16; 8] = [0x5303, 0x5303, 0x5304, 0x5305, 0x5305, 0x5304, 0x5303, 0x1234];

pub fn value(s: &mut Src) -> u16 {
    TYPES[(byte(s) % 8) as usize]
}

pub fn known(v: u16) -> Kind {
    match kind(v) {
        Some(k) => k,
        None => Kind { value: v, outputs: 1, tagged: false, key_len: 3, max_public_key: 99, min_request: 1, max_request: 9, response: 2 },
    }
}

pub fn make(v: u16, a: u8, b: u8, from: u64, to: u64) -> Entry {
    let mut key = Vec::new();
    key.push((v % 16) as u8);
    key.resize(REF_LEN, a);
    key.resize(known(v).key_len, b);
    Entry { kind: v, key, not_before: from, not_after: to }
}

pub fn entry(s: &mut Src) -> Entry {
    let v = value(s);
    let id = byte(s);
    let from = time(s);
    let to = time(s);
    let mut e = make(v, id % 4, id / 4 % 4, from, to);
    if id >= 250 {
        e.key[0] = 9;
    } else if id >= 245 {
        e.key.push(0);
    }
    e
}

pub fn entries(s: &mut Src) -> Vec<Entry> {
    let n = byte(s) % 5;
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        out.push(entry(s));
        i += 1;
    }
    out
}

/// n well-spaced keys, newest first.
pub fn many(n: usize, tag: u8) -> Vec<Entry> {
    let mut out = Vec::new();
    let mut i = n;
    while i > 0 {
        let mut e = make(0x5303, tag, 0, 10 * i as u64, 10 * i as u64 + 10);
        e.key[1] = i as u8;
        e.key[2] = (i >> 8) as u8;
        out.push(e);
        i -= 1;
    }
    out
}

pub fn text(s: &mut Src) -> Vec<u8> {
    match byte(s) % 16 {
        0 => Vec::new(),
        1 => b"a.example".to_vec(),
        2 => b"A.example:443".to_vec(),
        3 => b"b,a.example".to_vec(),
        4 => b"https://i".to_vec(),
        5 => b"https://i/r".to_vec(),
        6 => b"//x".to_vec(),
        7 => b"/r".to_vec(),
        8 => b"r".to_vec(),
        9 => b"x:y".to_vec(),
        10 => b"i".to_vec(),
        11 => b"b,c".to_vec(),
        12 => b"a b".to_vec(),
        13 => b"\"\\".to_vec(),
        14 => b"i".to_vec(),
        _ => b"a.example".to_vec(),
    }
}

pub fn extension(s: &mut Src) -> Vec<u8> {
    match byte(s) % 4 {
        0 => [0, 0].to_vec(),
        1 => [0, 5, 0, 1, 0, 1, 7].to_vec(),
        2 => Vec::new(),
        _ => [0, 1].to_vec(),
    }
}

pub fn texts(s: &mut Src, ext: bool) -> Vec<Vec<u8>> {
    let n = byte(s) % 3;
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        out.push(if ext { extension(s) } else { text(s) });
        i += 1;
    }
    out
}

pub fn directory(s: &mut Src) -> Directory {
    let uri = text(s);
    Directory { uri, keys: entries(s) }
}

pub fn consistent(s: &mut Src) -> Consistent {
    let listed = directory(s);
    Consistent { listed }
}

pub fn challenge(s: &mut Src) -> Challenge {
    let v = value(s);
    let issuer = text(s);
    let context = alloc::vec![1u8; (byte(s) % 3) as usize * 16];
    Challenge { kind: v, issuer, context, origin_info: text(s) }
}

pub fn offer(s: &mut Src) -> Offer {
    let c = challenge(s);
    let token_key = if bit(s) { Some(entry(s).key) } else { None };
    let max_age = if bit(s) { Some(time(s)) } else { None };
    Offer { challenge: c, token_key, max_age, extensions: extension(s) }
}

pub fn offers(s: &mut Src) -> Vec<Offer> {
    let n = byte(s) % 3;
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        out.push(offer(s));
        i += 1;
    }
    out
}

pub fn cells(s: &mut Src) -> Vec<Cell> {
    let n = byte(s) % 3;
    let mut out = Vec::new();
    let mut i = 0;
    while i <= n {
        let info = text(s);
        out.push(Cell { info, extensions: extension(s) });
        i += 1;
    }
    out
}

pub fn config(s: &mut Src) -> Config {
    let k = known(value(s));
    let issuer = text(s);
    let base = text(s);
    let request_url = text(s);
    let key_base = text(s);
    let origins = if bit(s) { Some(texts(s, false)) } else { None };
    let cells = cells(s);
    let f = byte(s);
    let n = byte(s);
    let window = time(s);
    let period = time(s) | 1;
    Config {
        kind: k,
        issuer,
        base,
        request_url,
        key_base,
        origins,
        cells,
        batch: (n / 4 % 2 + 1) as usize,
        window,
        period,
        failures: (n / 16 % 4) as usize,
        sealed: f & 4 == 4,
    }
}

const RUNS: [usize; 8] = [32, 56, 139, 255, 50816, 57344, 73728, 170224];

/// d, with 0xee and the byte k after it replaced by RUNS[k % 8] times the letter a.
pub fn expand(d: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < d.len() {
        if d[i] == 0xee && i + 1 < d.len() {
            let n = out.len() + RUNS[(d[i + 1] % 8) as usize];
            out.resize(n, 97);
            i += 2;
        } else {
            out.push(d[i]);
            i += 1;
        }
    }
    out
}

pub fn code(e: Error) -> u64 {
    match e {
        Error::Malformed => 1,
        Error::Unsupported => 2,
        Error::Directory => 3,
        Error::NoKey => 4,
        Error::Extensions => 5,
        Error::Challenge => 6,
        Error::Forged => 7,
        Error::Spent => 8,
        Error::Store => 9,
        Error::Budget => 10,
        Error::Empty => 11,
        Error::Refused => 12,
        Error::Network => 13,
        Error::Oprf(x) => 100 + x as u64,
    }
}

fn put_all(b: &[u8], out: &mut Vec<u64>) {
    let mut i = 0;
    while i < b.len() {
        out.push(b[i] as u64);
        i += 1;
    }
}

/// The length, and the string or its two ends.
pub fn put(b: &[u8], out: &mut Vec<u64>) {
    out.push(b.len() as u64);
    if b.len() <= 900 {
        put_all(b, out);
    } else {
        put_all(&b[..40], out);
        put_all(&b[b.len() - 40..], out);
    }
}

pub fn put_list(l: &[Vec<u8>], out: &mut Vec<u64>) {
    out.push(l.len() as u64);
    let mut i = 0;
    while i < l.len() {
        put(&l[i], out);
        i += 1;
    }
}

pub fn put_result(r: Result<Vec<u8>, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(b) => put(&b, out),
        Err(e) => out.push(1000 + code(e)),
    }
}

pub fn put_option(r: &Option<Vec<u8>>, out: &mut Vec<u64>) {
    match r {
        Some(b) => put(b, out),
        None => out.push(999),
    }
}

pub fn put_entry(e: &Entry, out: &mut Vec<u64>) {
    out.extend_from_slice(&[e.kind as u64, e.not_before, e.not_after]);
    put(&e.key, out);
}

pub fn put_entries(l: &[Entry], out: &mut Vec<u64>) {
    out.push(l.len() as u64);
    let mut i = 0;
    while i < l.len() {
        put_entry(&l[i], out);
        i += 1;
    }
}

pub fn put_directory(d: &Directory, out: &mut Vec<u64>) {
    put(&d.uri, out);
    put_entries(&d.keys, out);
}

pub fn put_consistent(c: &Consistent, out: &mut Vec<u64>) {
    put_directory(&c.listed, out);
}

pub fn put_challenge(c: &Challenge, out: &mut Vec<u64>) {
    out.push(c.kind as u64);
    put(&c.issuer, out);
    put(&c.context, out);
    put(&c.origin_info, out);
}

pub fn put_offer(o: &Offer, out: &mut Vec<u64>) {
    put_challenge(&o.challenge, out);
    put_option(&o.token_key, out);
    sylvanite_core::cosim::util::opt(o.max_age, out);
    put(&o.extensions, out);
}

pub fn put_token(t: &Token, out: &mut Vec<u64>) {
    out.push(t.kind as u64);
    put(&t.nonce, out);
    put(&t.digest, out);
    put(&t.key_id, out);
    put(&t.auth, out);
}

pub fn put_credential(c: &Credential, out: &mut Vec<u64>) {
    put_token(&c.token, out);
    put(&c.extensions, out);
}
