//! Helpers for the cases of reduce.
use sylvanite_core::params::HW;
use crate::act::Msg;
use crate::cosim::walk::sum;
use alloc::vec::Vec;
use sylvanite_core::keygen::{self, Key};
use sylvanite_core::pack::words_to_bytes;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::tags::tag;
use sylvanite_core::xof::Digest;
use sylvanite_core::client;

pub fn m1(a: &[u8]) -> Msg {
    let mut m = Vec::new();
    m.push(a.to_vec());
    m
}

pub fn m2(a: &[u8], b: &[u8]) -> Msg {
    let mut m = m1(a);
    m.push(b.to_vec());
    m
}

pub fn m3(a: &[u8], b: &[u8], c: &[u8]) -> Msg {
    let mut m = m2(a, b);
    m.push(c.to_vec());
    m
}

pub fn m4(a: &[u8], b: &[u8], c: &[u8], d: &[u8]) -> Msg {
    let mut m = m3(a, b, c);
    m.push(d.to_vec());
    m
}

pub fn sums(m: &[Vec<u8>], out: &mut Vec<u64>) {
    let mut i = 0;
    while i < m.len() {
        out.push(sum(&m[i]));
        i += 1;
    }
}

fn put(v: &mut Vec<u8>, b: &[u8]) {
    words_to_bytes(&[b.len() as u64], v);
    v.extend_from_slice(b);
}

/// The string that a protocol hash of this kind absorbs.
pub fn absorbed(id: u8, kind: u8, kid: &[u8], a: &[u8], b: &[u8], c: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    words_to_bytes(&[tag(id, kind, 0)], &mut v);
    put(&mut v, kid);
    put(&mut v, a);
    put(&mut v, b);
    put(&mut v, c);
    v
}

pub fn kid_bytes(kid: &Digest) -> Vec<u8> {
    let mut v = Vec::new();
    words_to_bytes(kid, &mut v);
    v
}

pub fn keys(cx: &Ctx, seed: u64) -> (Vec<u8>, Vec<u8>) {
    let Ok(k) = keygen::generate(cx, &[seed; HW]) else { panic!() };
    k
}

/// The key, without checking its proof.
pub fn key_of(cx: &Ctx, pk: &[u8]) -> Key {
    let Ok(short) = keygen::shorten(cx, pk) else { panic!() };
    let Ok(k) = keygen::load_short(cx, &short) else { panic!() };
    k
}

pub fn request(cx: &Ctx, key: &Key, info: &[u8], seed: u64) -> Vec<u8> {
    let Ok((req, _)) = client::blind(cx, key, info, alloc::vec![alloc::vec![1u8; 1]; cx.s.n_main], &[seed; HW]) else { panic!() };
    req
}

pub fn with(b: &[u8], at: usize, v: u8) -> Vec<u8> {
    let mut r = b.to_vec();
    r[at] = v;
    r
}
