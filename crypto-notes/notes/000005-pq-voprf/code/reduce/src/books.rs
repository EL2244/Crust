//! The forger's tables, and the strings by which they are indexed.

use sylvanite_core::params::DIGEST_BYTES;
use crate::layer::num;
use crate::trie::{get, set, Trie};
use alloc::vec::Vec;
use sylvanite_core::pack::{bytes_to_words, words_to_bytes};
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::tags::{tag, H2};
use sylvanite_core::wire::ct_words;

pub fn join(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut k = a.to_vec();
    k.extend_from_slice(b);
    k
}

/// A key number of 16 bytes and a tag, such that a string may follow.
pub fn pair(i: &[u8], t: &[u8]) -> Vec<u8> {
    let mut k = join(i, &num(t.len() as u128));
    k.extend_from_slice(t);
    k
}

/// The part of a request that identifies it.
pub fn req_id(cx: &Ctx, p: &[u8], req: &[u8]) -> Vec<u8> {
    let n = 8 * ct_words(cx);
    if req.len() < n { join(p, req) } else { join(p, &req[0..n]) }
}

pub fn member(t: &Trie<bool>, k: &[u8]) -> bool {
    match get(t, k) {
        Some(_) => true,
        None => false,
    }
}

pub fn count(t: &Trie<u128>, k: &[u8]) -> u128 {
    match get(t, k) {
        Some(n) => *n,
        None => 0,
    }
}

/// The value of the random function at k. If it has none yet, the fresh words w become its value.
pub fn rand(t: Trie<Vec<u8>>, k: Vec<u8>, w: &[u64]) -> (Trie<Vec<u8>>, Vec<u8>) {
    match get(&t, &k) {
        Some(y) => {
            let v = y.clone();
            (t, v)
        }
        None => {
            let mut y = Vec::new();
            words_to_bytes(w, &mut y);
            let v = y.clone();
            (set(t, k, y), v)
        }
    }
}

/// The word at byte o, if it is there.
pub fn word(b: &[u8], o: usize) -> Option<u64> {
    if b.len() < 8 || o > b.len() - 8 {
        return None;
    }
    let Some(w) = bytes_to_words(&b[o..o + 8]) else { return None };
    Some(w[0])
}

/// The end of the field that starts at byte o.
pub fn field(b: &[u8], o: usize) -> Option<usize> {
    let Some(n) = word(b, o) else { return None };
    if n > (b.len() - o - 8) as u64 { None } else { Some(o + 8 + n as usize) }
}

/// The reference, tag and input in a call of H2.
pub fn parse(cx: &Ctx, b: &[u8]) -> Option<(Vec<u8>, Vec<u8>, Vec<u8>)> {
    let Some(h) = word(b, 0) else { return None };
    if h != tag(cx.s.id, H2, 0) {
        return None;
    }
    let Some(e0) = field(b, 8) else { return None };
    let Some(e1) = field(b, e0) else { return None };
    let Some(e2) = field(b, e1) else { return None };
    let Some(e3) = field(b, e2) else { return None };
    if e0 != 16 + DIGEST_BYTES || e3 != b.len() {
        return None;
    }
    let mut r = Vec::new();
    r.push(cx.s.id);
    r.extend_from_slice(&b[16..16 + DIGEST_BYTES]);
    Some((r, b[24 + DIGEST_BYTES..e1].to_vec(), b[e1 + 8..e2].to_vec()))
}
