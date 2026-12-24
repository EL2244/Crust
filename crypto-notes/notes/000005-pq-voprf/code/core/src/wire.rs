//! Byte encodings (SPEC.md 3.2, 9).

use crate::params::{DIGEST_BYTES, FP_BYTES, HW};
use crate::params_ctx::{Ctx, F};
use crate::pack::{decompress_vec, pack, packed_words, unpack, words_to_bytes};
use crate::xof::Digest;
use alloc::vec::Vec;
use sylvanite_ct::{public64, public_bool};

pub const VERSION: u8 = 1;

/// Appends enc(x).
pub fn put_fp(cx: &Ctx, x: &F, out: &mut Vec<u8>) {
    out.extend_from_slice(&cx.fc.to_bytes(x));
}

/// Appends the encodings of the entries of x.
pub fn put_fps(cx: &Ctx, x: &[F], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < x.len() {
        put_fp(cx, &x[i], out);
        i += 1;
    }
}

/// Reads n encoded elements from the start of b, which holds at least FP_BYTES n bytes.
pub fn get_fps(cx: &Ctx, b: &[u8], n: usize) -> Option<Vec<F>> {
    let mut out = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while i < n {
        match cx.fc.from_bytes(&b[i * FP_BYTES..(i + 1) * FP_BYTES]) {
            Some(x) => {
                out.push(x);
                i += 1;
            }
            None => {
                ok = false;
                i = n;
            }
        }
    }
    if ok { Some(out) } else { None }
}

/// The digest in w[0..HW].
pub fn digest_at(w: &[u64]) -> Digest {
    let mut d = [0u64; HW];
    d.copy_from_slice(&w[0..HW]);
    d
}

/// 1 if the digests differ, else 0.
pub fn differ(a: &Digest, b: &Digest) -> u64 {
    let mut x = 0;
    let mut i = 0;
    while i < HW {
        x |= a[i] ^ b[i];
        i += 1;
    }
    (x | 0u64.wrapping_sub(x)) >> 63
}

/// Whether two digests are equal. Only the verdict becomes public; every caller returns it.
pub fn digest_eq(a: &Digest, b: &Digest) -> bool {
    public64(differ(a, b)) == 0
}

/// The version and suite bytes.
pub fn header(cx: &Ctx) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(VERSION);
    out.push(cx.s.id);
    out
}

pub fn header_ok(cx: &Ctx, b: &[u8]) -> bool {
    if b.len() < 2 {
        return false;
    }
    // The verdict is returned; b may be a secret key.
    public_bool((b[0] ^ VERSION) | (b[1] ^ cx.s.id) == 0)
}

/// The public matrices B, U, V, on values.
pub struct Body {
    pub rho: Digest,
    pub b: Vec<u64>,
    pub u: Vec<u64>,
    pub v: Vec<u64>,
}

/// Words in an encoded body.
pub fn body_words(cx: &Ctx) -> usize {
    let s = &cx.s;
    let qb = cx.rg.zq.bits;
    let tm = s.tau * s.m;
    HW + packed_words(qb, s.n * s.m * s.deg) + packed_words(qb, s.n * tm * s.deg) + packed_words(qb, s.m * tm * s.deg)
}

pub fn put_body(cx: &Ctx, x: &Body) -> Vec<u64> {
    let qb = cx.rg.zq.bits;
    let mut out = x.rho.to_vec();
    pack(qb, &x.b, &mut out);
    pack(qb, &x.u, &mut out);
    pack(qb, &x.v, &mut out);
    out
}

/// Reads a body from the first body_words words of w.
pub fn get_body(cx: &Ctx, w: &[u64]) -> Option<Body> {
    let s = &cx.s;
    let qb = cx.rg.zq.bits;
    let tm = s.tau * s.m;
    let nb = s.n * s.m * s.deg;
    let nu = s.n * tm * s.deg;
    let ou = HW + packed_words(qb, nb);
    let ov = ou + packed_words(qb, nu);
    let Some(b) = unpack(qb, nb, s.q, w, HW) else { return None };
    let Some(u) = unpack(qb, nu, s.q, w, ou) else { return None };
    let Some(v) = unpack(qb, s.m * tm * s.deg, s.q, w, ov) else { return None };
    Some(Body { rho: digest_at(w), b, u, v })
}

/// Words in cu.
fn cu_words(cx: &Ctx) -> usize {
    packed_words(cx.s.du as u32, cx.s.cts * cx.s.n * cx.s.deg)
}

/// Words in ct = cu || cv.
pub fn ct_words(cx: &Ctx) -> usize {
    cu_words(cx) + packed_words(cx.s.dv as u32, cx.s.cts * cx.s.m * cx.s.deg)
}

/// The bytes of ct.
pub fn put_ct(cx: &Ctx, cu: &[u64], cv: &[u64]) -> Vec<u8> {
    let mut w = Vec::new();
    pack(cx.s.du as u32, cu, &mut w);
    pack(cx.s.dv as u32, cv, &mut w);
    let mut out = Vec::new();
    words_to_bytes(&w, &mut out);
    out
}

/// The decompressed (u, v) from the first ct_words words of w.
pub fn get_ct(cx: &Ctx, w: &[u64]) -> Option<(Vec<u64>, Vec<u64>)> {
    let s = &cx.s;
    let du = s.du as u32;
    let dv = s.dv as u32;
    let Some(cu) = unpack(du, s.cts * s.n * s.deg, 1u64 << du, w, 0) else { return None };
    let Some(cv) = unpack(dv, s.cts * s.m * s.deg, 1u64 << dv, w, cu_words(cx)) else { return None };
    Some((decompress_vec(&cx.rg.zq, &cu, du), decompress_vec(&cx.rg.zq, &cv, dv)))
}

/// Bytes in a response.
pub fn response_len(cx: &Ctx) -> usize {
    cx.s.n_main * FP_BYTES + if cx.s.slots > cx.s.n_main { DIGEST_BYTES } else { 0 }
}
