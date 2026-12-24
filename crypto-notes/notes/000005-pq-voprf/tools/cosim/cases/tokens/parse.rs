//! Readers and writers.
use crate::cosim::values::*;
use crate::kind::{form, kind, parameters, request_media, response_media};
use crate::message::*;
use crate::record::*;
use crate::{auth, b64, bytes, issuer, json, mac};
use alloc::vec::Vec;
use sylvanite_core::cosim::util::opt;

pub fn json(d: &[u8]) -> Vec<u64> {
    let mut out = Vec::new();
    match json::read_directory(d) {
        Ok(x) => {
            put_directory(&x, &mut out);
            put(&json::write_directory(&x), &mut out);
        }
        Err(e) => out.push(code(e)),
    }
    out
}

fn offers_out(l: &[auth::Offer], out: &mut Vec<u64>) {
    let mut i = 0;
    while i < l.len() {
        put_offer(&l[i], out);
        put(&auth::write_offer(&l[i]), out);
        i += 1;
    }
}

pub fn header(d: &[u8]) -> Vec<u64> {
    let mut out = Vec::new();
    offers_out(&auth::read_offers(d), &mut out);
    match auth::read_credential(d) {
        Ok(c) => {
            put_credential(&c, &mut out);
            put(&auth::write_credential(&c), &mut out);
        }
        Err(e) => out.push(code(e)),
    }
    out
}

fn pair(r: Option<(&[u8], &[u8])>, out: &mut Vec<u64>) {
    match r {
        Some((a, b)) => {
            put(a, out);
            put(b, out);
        }
        None => out.push(999),
    }
}

fn put_request(r: &Request, out: &mut Vec<u64>) {
    out.extend_from_slice(&[r.kind.value as u64, r.truncated as u64]);
    put(&r.blinded, out);
    put(&r.extensions, out);
    put(&write_request(r.kind.value, r.truncated, &r.blinded, &r.extensions), out);
}

fn requests(b: &[u8], out: &mut Vec<u64>) {
    match read_request(b) {
        Ok(r) => put_request(&r, out),
        Err(e) => out.push(code(e)),
    }
    match split_requests(b) {
        Ok(l) => out.push(100 + l.len() as u64),
        Err(e) => out.push(code(e)),
    }
}

fn options(l: &[Option<Vec<u8>>], out: &mut Vec<u64>) {
    let mut i = 0;
    while i < l.len() {
        put_option(&l[i], out);
        i += 1;
    }
}

fn responses(b: &[u8], out: &mut Vec<u64>) {
    match split_responses(b, &[known(0x5303), known(7)]) {
        Ok(l) => {
            options(&l, out);
            put(&join_responses(&[0x5303, 7], &l), out);
        }
        Err(e) => out.push(code(e)),
    }
}

fn challenges(b: &[u8], out: &mut Vec<u64>) {
    match read_challenge(b) {
        Ok(c) => {
            put_challenge(&c, out);
            put(&challenge_digest(&c.clone()), out);
            out.push(allows_origin(&c.origin_info, &c.issuer) as u64);
        }
        Err(e) => out.push(code(e)),
    }
    match read_token(b) {
        Ok(t) => put_token(&t, out),
        Err(e) => out.push(code(e)),
    }
}

fn small(b: &[u8], out: &mut Vec<u64>) {
    pair(get_var(b), out);
    pair(get_extensions(b), out);
    out.push(is_extensions(b) as u64);
    number(b, out);
    keyed(b, out);
}

fn number(b: &[u8], out: &mut Vec<u64>) {
    match bytes::get64(b) {
        Some((x, rest)) => out.extend_from_slice(&[x, rest.len() as u64]),
        None => out.push(999),
    }
}

fn keyed(b: &[u8], out: &mut Vec<u64>) {
    match bytes::take(b, 32) {
        Some((head, rest)) => {
            let mut x = [0u8; 32];
            x.copy_from_slice(head);
            put(&x, out);
            put(rest, out);
            put(&mac::mac(&x, rest), out);
            out.push(mac::check(&x, &[], rest) as u64);
        }
        None => out.push(999),
    }
}

fn words(b: &[u8], out: &mut Vec<u64>) {
    put_option(&b64::decode(b), out);
    put(&b64::encode(b), out);
    put(&bytes::hex(b), out);
    opt(bytes::parse_decimal(b), out);
    put(&bare(b), out);
    out.push(crate::accept::secure(b, &[]) as u64);
    out.push(crate::accept::secure(&[], b) as u64);
    match issuer::limit(b) {
        Ok((f, n)) => out.extend_from_slice(&[f as u64, n as u64]),
        Err(e) => out.push(e as u64),
    }
}

fn types(b: &[u8], out: &mut Vec<u64>) {
    if b.len() < 2 {
        return;
    }
    let v = 256 * b[0] as u16 + b[1] as u16;
    out.extend_from_slice(&parameters(v));
    put(&request_media(v as u8), out);
    put(&response_media(v as u8), out);
    let Some(k) = kind(v) else { return };
    out.extend_from_slice(&[k.value as u64, k.outputs as u64, k.tagged as u64, k.key_len as u64, k.max_public_key as u64]);
    out.extend_from_slice(&[k.min_request as u64, k.max_request as u64, k.response as u64, form(&k) as u64]);
}

fn stored(b: &[u8], out: &mut Vec<u64>) {
    match read_mirror(b) {
        Some(m) => {
            put_directory(&m.served, out);
            put_entries(&m.seen, out);
            put_entries(&m.dropped, out);
            put(&write_mirror(&m.clone()), out);
        }
        None => out.push(999),
    }
}

fn kept(b: &[u8], out: &mut Vec<u64>) {
    match read_wallet(b) {
        Some(w) => put(&write_wallet(&w), out),
        None => out.push(999),
    }
    match read_times(b) {
        Some(t) => {
            out.extend_from_slice(&t);
            put(&write_times(&t), out);
        }
        None => out.push(999),
    }
}

/// The first byte chooses the readers.
pub fn wire(d: &[u8]) -> Vec<u64> {
    let mut out = Vec::new();
    if d.len() == 0 {
        return out;
    }
    let b = expand(&d[1..]);
    match d[0] % 8 {
        0 => requests(&b, &mut out),
        1 => responses(&b, &mut out),
        2 => challenges(&b, &mut out),
        3 => small(&b, &mut out),
        4 => words(&d[1..], &mut out),
        5 => types(&b, &mut out),
        6 => stored(&b, &mut out),
        _ => kept(&b, &mut out),
    }
    out
}
