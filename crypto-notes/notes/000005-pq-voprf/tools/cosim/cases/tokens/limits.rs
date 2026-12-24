//! Limits, and cases that the byte-string readers do not form.
use crate::accept::config_ok;
use crate::cosim::rules::*;
use crate::cosim::values::*;
use crate::directory::*;
use crate::issuer::keys_ok;
use crate::message::{challenge_ok, Challenge};
use crate::mirror::{self, Mirror};
use crate::{auth, host, json, spent, table};
use alloc::vec::Vec;

fn dir(keys: Vec<Entry>) -> Directory {
    Directory { uri: Vec::new(), keys }
}

/// runs: 2, counted
pub fn directories(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    put_renewal(shipped(dir(many(1024 + x[0] as usize, 1)), 1), &mut out);
    out
}

/// runs: 6, counted
pub fn mirrors(x: &[u64; 16]) -> Vec<u64> {
    let mut m = Mirror { served: dir(many(1, 1)), at: 0, seen: Vec::new(), dropped: Vec::new() };
    m.served.keys[0].not_after = 19;
    let mut d = dir(many(1, 2));
    match x[0] {
        0 => d.keys = many(1025, 1),
        1 => m.served.keys = many(1025, 1),
        2 => m.seen = many(4097, 1),
        3 => m.dropped = many(4097, 1),
        4 => m.seen = many(4096, 3),
        _ => m.dropped = many(4096, 3),
    }
    let mut out = Vec::new();
    put_mirror(mirror::first(d.clone(), 1, 1), &mut out);
    put_mirror(mirror::next(&m, d, 19, 1), &mut out);
    out
}

/// A key is dropped before or after its end, beside a newer key, an older key and a key of another type.
/// runs: 8, counted
pub fn drops(x: &[u64; 16]) -> Vec<u64> {
    let gone = make(0x5303, 1, 0, 10 * DAY, 20 * DAY);
    let stays = [make(0x5303, 2, 0, 18 * DAY, 40 * DAY), make(0x5303, 2, 0, 0, 40 * DAY), make(0x5304, 2, 0, 0, 40 * DAY), make(0x5303, 2, 0, 0, 9 * DAY)];
    let other = stays[(x[0] % 4) as usize].clone();
    let keys = [other.clone(), gone].to_vec();
    let m = Mirror { served: dir(keys.clone()), at: 0, seen: keys, dropped: Vec::new() };
    let mut out = Vec::new();
    put_mirror(mirror::next(&m, dir([other].to_vec()), 20 * DAY - x[0] / 4, 7 * DAY), &mut out);
    out
}

/// The horizon, the tail after a newer key, and a gap.
/// runs: 2, counted
pub fn tails(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    put_mirror(mirror::first(dir([make(0x5303, 1, 0, 0, HORIZON + x[0])].to_vec()), 0, 7 * DAY), &mut out);
    let keys = [make(0x5303, 2, 0, 10 * DAY, 20 * DAY), make(0x5303, 1, 0, 0, 10 * DAY + TAIL + x[0])];
    out.push(spaced(&keys, 7 * DAY) as u64);
    out.push(current(&Consistent { listed: dir(keys.to_vec()) }, 0x5303, 20 * DAY - x[0]).is_some() as u64);
    out
}

/// A list, and keys with the same truncated id.
/// runs: 1
pub fn clashes(x: &[u64; 16]) -> Vec<u64> {
    let old = make(0x5303, 1, 0, 0, 20 * DAY);
    let new = make(0x5303, 2, 0, 10 * DAY, 30 * DAY);
    let mut out = Vec::new();
    put_renewal(shipped(dir([new, old].to_vec()), 7 * DAY), &mut out);
    out.push(early(&many(1, 1), &[], &many(1, 2), 99, 0) as u64);
    out.push(early(&many(1, 1), &many(1, 2), &[], 99, 99) as u64);
    let keys = [make(0x5303, 5, 0, 0, 9), make(0x5303, 7, 0, 0, 9), make(0x5303, 11, 0, 0, 9), make(0x5303, x[0] as u8 | 128, 0, 0, 9)];
    out.extend_from_slice(&[key_id(&keys[0])[31] as u64, key_id(&keys[2])[31] as u64, keys_ok(&keys) as u64]);
    out.push(keys_ok(&[make(0x5303, 1, 0, 0, 9), make(0x5303, 1, 0, 9, 19)]) as u64);
    out.push(crate::message::get_request(&[0x53, 3]).is_ok() as u64);
    out
}

/// runs: 1
pub fn texts(x: &[u64; 16]) -> Vec<u64> {
    let long = alloc::vec![97u8; auth::MAX_FIELD + 1];
    let mut c = Challenge { kind: x[0] as u16, issuer: long[..65536].to_vec(), context: Vec::new(), origin_info: Vec::new() };
    let mut out = Vec::new();
    out.push(challenge_ok(&c) as u64);
    c.issuer = long[..1].to_vec();
    c.origin_info = long[..65536].to_vec();
    out.push(challenge_ok(&c) as u64);
    out.push(auth::read_offers(&long).len() as u64);
    out.push(auth::read_credential(&long).is_ok() as u64);
    out.push(json::read_directory(&long).is_ok() as u64);
    out
}

fn fill(t: &mut table::Table, n: u8, out: &mut Vec<u64>) {
    let mut i = 0;
    while i < n {
        out.push(table::push(t, &[i; 32]) as u64);
        i += 1;
    }
}

fn position(t: &table::Table, x: u8) -> u64 {
    match table::find(t, &[x; 32]) {
        Some(i) => i as u64,
        None => 999,
    }
}

/// runs: 2
pub fn growing(x: &[u64; 16]) -> Vec<u64> {
    let mut t = table::new([x[0] as u8; 32]);
    let mut out = Vec::new();
    fill(&mut t, 18, &mut out);
    out.extend_from_slice(&[position(&t, 0), position(&t, 7), position(&t, 17), position(&t, 18), t.heads.len() as u64]);
    out
}

fn logs(s: &mut spent::Spent) {
    let mut i = 0;
    while i < spent::MAX_LOGS {
        spent::load_log(s, 1 + i as u64, &[]);
        i += 1;
    }
}

/// Full tables (wrap/tokens/table.rs) and the most logs.
/// runs: 1
pub fn full(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut q = table::new([x[0] as u8; 32]);
    fill(&mut q, 41, &mut out);
    let mut s = spent::new([1; 32]);
    let mut disk = Rigged { fails: 0, calls: Vec::new() };
    out.push(spent::load_log(&mut s, 9999, &[0; 1400]) as u64);
    out.push(status(spent::insert(&mut s, &mut disk, &[1; 32], 9999, 0)));
    logs(&mut s);
    out.push(status(spent::insert(&mut s, &mut disk, &[1; 32], 8888, 0)));
    out.extend_from_slice(&disk.calls);
    out
}

/// runs: 24
pub fn lengths(x: &[u64; 16]) -> Vec<u64> {
    let mut b = Vec::new();
    crate::message::put_len(&mut b, x[0]);
    crate::message::put_len(&mut b, 0x4000_0000 - x[1] % 2);
    sylvanite_core::cosim::util::widen(&b)
}

/// runs: 40, counted
pub fn hosting(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    out.push(host::answers(401 - x[0] % 2, false, b"https", b"a") as u64);
    out.push(host::answers(401, x[0] % 4 == 0, b"http", b"a") as u64);
    out
}
