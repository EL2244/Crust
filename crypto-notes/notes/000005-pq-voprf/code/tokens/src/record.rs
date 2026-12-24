//! The forms in which clients and mirrors store their state. For clients the empty string stands for an absent record.

use crate::directory::{entry_ok, Directory, Entry, MAX_KEYS};
use crate::message::{get_be, get_token, get_vec, put_be, put_vec, value, write_token, Token, MAX_EXTENSIONS};
use crate::mirror::{Mirror, MAX_SEEN};
use alloc::vec::Vec;
use sylvanite_ct::public_slice;

/// The most tokens in one wallet record, which is one shelf (desk.rs).
pub const MAX_HELD: usize = 1024;
/// The largest limit on failed sessions.
pub const MAX_OPEN: usize = 1024;

/// A count in two bytes, at most `limit`.
fn get_count(b: &[u8], limit: usize) -> Option<(u64, &[u8])> {
    match get_be(b, 2) {
        Some((n, rest)) => {
            if n <= limit as u64 { Some((n, rest)) } else { None }
        }
        None => None,
    }
}

fn put_entry(out: &mut Vec<u8>, e: &Entry) {
    put_be(out, e.kind as u64, 2);
    put_vec(out, &e.key, 2);
    put_be(out, e.not_before, 8);
    put_be(out, e.not_after, 8);
}

fn get_entry(b: &[u8]) -> Option<(Entry, &[u8])> {
    let Some((kind, b)) = get_be(b, 2) else { return None };
    let Some((key, b)) = get_vec(b, 2) else { return None };
    let Some((not_before, b)) = get_be(b, 8) else { return None };
    let Some((not_after, b)) = get_be(b, 8) else { return None };
    let e = Entry { kind: kind as u16, key: key.to_vec(), not_before, not_after };
    if entry_ok(&e) { Some((e, b)) } else { None }
}

fn put_entries(out: &mut Vec<u8>, keys: &[Entry]) {
    put_be(out, keys.len() as u64, 2);
    let mut i = 0;
    while i < keys.len() {
        put_entry(out, &keys[i]);
        i += 1;
    }
}

fn get_entries(b: &[u8], limit: usize) -> Option<(Vec<Entry>, &[u8])> {
    let Some((n, b)) = get_count(b, limit) else { return None };
    let mut out = Vec::new();
    let mut rest = b;
    let mut ok = true;
    let mut i = 0;
    while ok && i < n {
        match get_entry(rest) {
            Some((x, more)) => {
                out.push(x);
                rest = more;
            }
            None => ok = false,
        }
        i += 1;
    }
    if ok { Some((out, rest)) } else { None }
}

fn put_directory(out: &mut Vec<u8>, d: &Directory) {
    put_vec(out, &d.uri, 2);
    put_entries(out, &d.keys);
}

fn get_directory(b: &[u8]) -> Option<(Directory, &[u8])> {
    let Some((uri, b)) = get_vec(b, 2) else { return None };
    let Some((keys, b)) = get_entries(b, MAX_KEYS) else { return None };
    Some((Directory { uri: uri.to_vec(), keys }, b))
}

/// m keeps the limits of mirror.rs, its entries satisfy `entry_ok`, and its URI is shorter than 2^16 bytes.
pub fn write_mirror(m: &Mirror) -> Vec<u8> {
    let mut out = Vec::new();
    put_directory(&mut out, &m.served);
    put_be(&mut out, m.at, 8);
    put_entries(&mut out, &m.seen);
    put_entries(&mut out, &m.dropped);
    out
}

pub fn read_mirror(b: &[u8]) -> Option<Mirror> {
    let Some((served, b)) = get_directory(b) else { return None };
    let Some((at, b)) = get_be(b, 8) else { return None };
    let Some((seen, b)) = get_entries(b, MAX_SEEN) else { return None };
    let Some((dropped, b)) = get_entries(b, MAX_SEEN) else { return None };
    if b.len() == 0 { Some(Mirror { served, at, seen, dropped }) } else { None }
}

/// A token with its extensions and the end of the period in which it serves.
#[derive(Clone)]
pub struct Held {
    pub token: Token,
    pub extensions: Vec<u8>,
    pub ends: u64,
}

/// Unspent tokens, oldest first. Each change raises the version, so that two states of one wallet differ in it.
pub struct Wallet {
    pub version: u64,
    pub held: Vec<Held>,
}

fn put_held(out: &mut Vec<u8>, c: &Held) {
    out.extend_from_slice(&write_token(&c.token));
    put_vec(out, &c.extensions, 2);
    put_be(out, c.ends, 8);
}

fn get_held(b: &[u8]) -> Option<(Held, &[u8])> {
    let Some((token, b)) = get_token(b) else { return None };
    let Some((extensions, b)) = get_vec(b, 2) else { return None };
    let Some((ends, b)) = get_be(b, 8) else { return None };
    if extensions.len() <= MAX_EXTENSIONS {
        // Public, as the key id.
        public_slice(extensions);
        Some((Held { token, extensions: extensions.to_vec(), ends }, b))
    } else {
        None
    }
}

/// At most MAX_HELD tokens, with extensions of at most MAX_EXTENSIONS bytes.
pub fn write_wallet(w: &Wallet) -> Vec<u8> {
    let mut out = Vec::new();
    put_be(&mut out, w.version, 8);
    put_be(&mut out, w.held.len() as u64, 2);
    let mut i = 0;
    while i < w.held.len() {
        put_held(&mut out, &w.held[i]);
        i += 1;
    }
    out
}

fn get_all_held(b: &[u8]) -> Option<(Vec<Held>, &[u8])> {
    let Some((n, b)) = get_count(b, MAX_HELD) else { return None };
    let mut out = Vec::new();
    let mut rest = b;
    let mut ok = true;
    let mut i = 0;
    while ok && i < n {
        match get_held(rest) {
            Some((x, more)) => {
                out.push(x);
                rest = more;
            }
            None => ok = false,
        }
        i += 1;
    }
    if ok { Some((out, rest)) } else { None }
}

/// The empty string gives version 0 with no tokens. At most MAX_HELD tokens.
pub fn read_wallet(b: &[u8]) -> Option<Wallet> {
    if b.len() == 0 {
        return Some(Wallet { version: 0, held: Vec::new() });
    }
    let Some((version, b)) = get_be(b, 8) else { return None };
    let Some((held, b)) = get_all_held(b) else { return None };
    if b.len() == 0 { Some(Wallet { version, held }) } else { None }
}

/// Start times of failed and open sessions, at most MAX_OPEN.
pub fn write_times(t: &[u64]) -> Vec<u8> {
    let mut out = Vec::new();
    put_be(&mut out, t.len() as u64, 2);
    let mut i = 0;
    while i < t.len() {
        put_be(&mut out, t[i], 8);
        i += 1;
    }
    out
}

/// The empty string gives no times. At most MAX_OPEN times.
pub fn read_times(b: &[u8]) -> Option<Vec<u64>> {
    if b.len() == 0 {
        return Some(Vec::new());
    }
    let Some((n, rest)) = get_count(b, MAX_OPEN) else { return None };
    if rest.len() as u64 != 8 * n {
        return None;
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < rest.len() {
        out.push(value(&rest[i..i + 8]));
        i += 8;
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};
    use super::*;
    use alloc::vec;

    #[test]
    fn directories() {
        let e = |x| Entry { kind: 0x5303, key: vec![3; REF_LEN], not_before: x, not_after: x + 9 };
        let d = Directory { uri: b"/r".to_vec(), keys: vec![e(2), e(1)] };
        let b = write_mirror(&Mirror { served: d, at: 1, seen: vec![e(2); MAX_SEEN], dropped: vec![] });
        assert_eq!(write_mirror(&read_mirror(&b).unwrap()), b);
    }

    #[test]
    fn wallets_and_times() {
        let token = Token { kind: 0x5304, nonce: [1; 32], digest: [2; 32], key_id: [3; 32], auth: [4; DIGEST_BYTES] };
        let w = |n| Wallet { version: 7, held: vec![Held { token: token.clone(), extensions: vec![0, 0], ends: 9 }; n] };
        let b = write_wallet(&w(MAX_HELD));
        assert_eq!(write_wallet(&read_wallet(&b).unwrap()), b);
        assert!(read_wallet(&b[..b.len() - 1]).is_none() && read_wallet(&write_wallet(&w(MAX_HELD + 1))).is_none());
        assert_eq!(read_wallet(&[]).unwrap().version, 0);
        assert_eq!(read_times(&write_times(&[1, u64::MAX])), Some(vec![1, u64::MAX]));
        assert_eq!((read_times(&[]), read_times(&[0]), read_times(&[0, 0, 0])), (Some(vec![]), None, None));
    }

    #[test]
    fn limits() {
        let e = |x| Entry { kind: 0x5303, key: vec![3; REF_LEN], not_before: 1, not_after: x };
        let read = |a, b, c, end| {
            let m = Mirror { served: Directory { uri: vec![], keys: vec![e(end); a] }, at: 0, seen: vec![e(2); b], dropped: vec![e(2); c] };
            read_mirror(&write_mirror(&m)).is_some()
        };
        assert!(read(1024, 4096, 4096, 2) && !read(1025, 0, 0, 2) && !read(0, 4097, 0, 2) && !read(0, 0, 4097, 2) && !read(1, 0, 0, 1));
        let token = Token { kind: 0x5304, nonce: [1; 32], digest: [2; 32], key_id: [3; 32], auth: [4; DIGEST_BYTES] };
        let wallet = |n, len| read_wallet(&write_wallet(&Wallet { version: 0, held: vec![Held { token: token.clone(), extensions: vec![0; len], ends: 0 }; n] }));
        assert!(wallet(1024, 256).is_some() && wallet(1025, 0).is_none() && wallet(1, 257).is_none());
        assert!(read_times(&write_times(&[0; 1024])).is_some() && read_times(&write_times(&[0; 1025])).is_none());
    }
}
