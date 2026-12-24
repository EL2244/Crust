use sylvanite_core::params::REF_LEN;
use alloc::vec::Vec;
use crate::directory::{current, entry_ok, key_id, key_path, repeats, shipped, valid, Consistent, Directory, Entry};
use crate::mirror;

const D: u64 = 86400;

fn entry(id: u64, from: u64) -> Entry {
    let mut key = Vec::new();
    key.push(3);
    key.resize(REF_LEN, id as u8);
    Entry { kind: 0x5303, key, not_before: from * D, not_after: (from + 30) * D }
}

/// The keys 3, 2, 1 that the bits of m select.
fn dir(m: u64, x: &[u64; 16]) -> Directory {
    let mut keys = Vec::new();
    if m & 4 != 0 {
        keys.push(entry(3, 118 + x[0] % 16));
    }
    if m & 2 != 0 {
        keys.push(entry(2, 105 + x[1] % 12));
    }
    if m & 1 != 0 {
        keys.push(entry(1, 100));
    }
    Directory { uri: Vec::new(), keys }
}

fn copy(m: u64, x: &[u64; 16]) -> Option<Directory> {
    if m % 16 >= 12 { None } else { Some(dir(m, x)) }
}

fn show(c: &Consistent, now: u64, out: &mut Vec<u64>) {
    out.push(valid(c, 0x5303, now).len() as u64);
    match current(c, 0x5303, now) {
        Some(e) => out.push(e.not_before),
        None => out.push(0),
    }
}

/// runs: 60
pub fn tokens_listed(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut now = 100 * D;
    let mut i = 0;
    while i < 4 {
        match copy(x[2 + i] | 1, x) {
            Some(d) => match shipped(d, 7 * D) {
                Ok(c) => show(&c, now + 6 * D, &mut out),
                Err(_) => out.push(2),
            },
            None => out.push(1),
        }
        now += (x[10 + i] % 5) * D;
        i += 1;
    }
    out
}

fn versions(mut m: mirror::Mirror, x: &[u64; 16], out: &mut Vec<u64>) {
    let mut i = 0;
    while i < 4 {
        match mirror::next(&m, dir(x[3 + i], x), m.at + (x[8 + i] % 6) * D, 7 * D) {
            Ok(n) => m = n,
            Err(_) => out.push(1),
        }
        out.push(m.dropped.len() as u64);
        i += 1;
    }
}

/// runs: 60
pub fn tokens_mirror(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    let e = entry(x[12], x[13] % 100);
    out.push(entry_ok(&e) as u64);
    out.push(key_id(&e)[0] as u64);
    out.push(key_path(&e).len() as u64);
    out.push(repeats(&dir(x[2], x).keys) as u64);
    out.push(shipped(dir(x[2], x), x[14]).is_ok() as u64);
    match mirror::first(dir(x[2], x), 98 * D, 7 * D) {
        Ok(m) => versions(m, x, &mut out),
        Err(_) => out.push(2),
    }
    out
}
