//! tokens: bytes, sha256, b64, mac, table.
use sylvanite_core::cosim::util::*;
use alloc::vec::Vec;
use crate::{b64, bytes as by, mac, sha256, table};

fn item(seed: u64) -> [u8; 32] {
    let mut a = [0; 32];
    a.copy_from_slice(&bytes(seed, 32));
    a
}

/// runs: 8
pub fn tok_sha(x: &[u64; 16]) -> Vec<u64> {
    let m = bytes(x[0], 50 + (x[1] % 20) as usize);
    let t = mac::mac(&item(x[2]), &m);
    let mut r = widen(&sha256::sha256(&m));
    r.extend_from_slice(&widen(&t));
    r.push(mac::check(&item(x[2]), &m, &t) as u64);
    r.push(mac::check(&item(x[2]), &m[1..], &t) as u64);
    r
}

pub fn tok_b64(x: &[u64; 16]) -> Vec<u64> {
    let m = bytes(x[0], (x[1] % 9) as usize);
    let mut s = b64::encode(&m);
    let mut r = widen(&s);
    r.push(b64::decode(&s).is_some() as u64);
    s.push(x[2] as u8);
    r.push(b64::decode(&s).is_some() as u64);
    s[0] = x[3] as u8;
    r.push(b64::decode(&s[..s.len() - 1]).is_some() as u64);
    r
}

fn read64(m: &[u8]) -> u64 {
    match by::get64(m) {
        Some((v, rest)) => v ^ rest.len() as u64,
        None => 0,
    }
}

pub fn tok_bytes(x: &[u64; 16]) -> Vec<u64> {
    let m = bytes(x[0], (x[1] % 40) as usize);
    let d = by::decimal(x[2]);
    let mut o = by::join(&by::hex(&m), &by::lower(&m));
    by::put16(&mut o, x[3] as u16);
    by::put64(&mut o, x[4]);
    by::put_vec16(&mut o, &d);
    let mut r = widen(&o);
    opt(by::parse_decimal(&d), &mut r);
    opt(by::parse_decimal(&by::join(&d, &d)), &mut r);
    opt(by::parse_decimal(&m), &mut r);
    r.push(read64(&m));
    let mut list = Vec::new();
    list.push(d.clone());
    r.push(by::listed(&list, &d) as u64 + 2 * by::listed(&list, &m) as u64 + 4 * by::starts_with(&o, &d) as u64);
    r
}

/// runs: 2
pub fn tok_table(x: &[u64; 16]) -> Vec<u64> {
    let mut t = table::new(item(x[0]));
    let mut r = Vec::new();
    let mut i = 0;
    while i < 20 {
        let a = item(2 * ((x[1] ^ i * i) % 12));
        r.push(match table::find(&t, &a) {
            Some(j) => j as u64 + 1,
            None => 0,
        });
        r.push(table::push(&mut t, &a) as u64);
        i += 1;
    }
    r
}
