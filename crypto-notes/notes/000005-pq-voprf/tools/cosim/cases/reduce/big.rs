//! keys, publish, on the small suites of wrap/core.
use sylvanite_core::params::HW;
use crate::consts::{GAUSS_B_P192T, GAUSS_P192T};
use crate::cosim::walk::sum;
use crate::keys::*;
use crate::publish::{self, is_public, try_key};
use crate::draw;
use alloc::vec::Vec;
use sylvanite_core::cosim::util::*;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::suites::toy;

fn put(cx: &Ctx, s: &Start, r: &mut Vec<u64>) {
    r.extend_from_slice(&s.a);
    r.extend_from_slice(&s.b);
    r.extend_from_slice(&s.u);
    r.extend_from_slice(&s.v);
    r.extend_from_slice(&widen(&cx.fc.to_bytes(&s.k0)));
    r.extend_from_slice(&widen(&cx.fc.to_bytes(&s.k1)));
}

/// runs: 6, counted
pub fn keys(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(0x80 + 16 * (x[0] % 3) as u8));
    let (n, m, q, d) = (cx.s.n, cx.s.m, cx.s.q, cx.s.deg);
    let i = (x[0] / 3) as usize;
    let mut r = Vec::new();
    let b = key_b(&cx, &below(x[1], n * n * d, q), &below(x[2], n * d, q), i % m, &words(x[3], words_b(&cx)));
    put(&cx, &b, &mut r);
    let w = cx.s.tau * m;
    let uv = key_uv(&cx, &below(x[4], (n + m) * n * d, q), &below(x[5], (n + m) * d, q), i % w, &words(x[6], words_uv(&cx)));
    put(&cx, &uv, &mut r);
    put(&cx, &key_prf(&cx, &words(x[7], words_prf(&cx))), &mut r);
    r.extend_from_slice(&widen(&symbol(&cx, &b.k0, &cx.fc.to_bytes(&uv.k0))));
    r.push(symbol(&cx, &b.k0, &[]).len() as u64);
    r
}

/// No fault; each challenge of the key proof failing; a long projection; no nonce; a failing stream of A.
/// runs: 7, counted
pub fn publish(x: &[u64; 16]) -> Vec<u64> {
    let mut s = toy([0x80, 0x90, 0x86, 0x88, 0x80, 0x80, 0x81][x[0] as usize]);
    if x[0] == 5 {
        s.pk.grind = 63;
    }
    let cx = Ctx::new(&s);
    let st = key_prf(&cx, &words(x[1], words_prf(&cx)));
    let cs = GAUSS_P192T;
    let n = publish::words(&cx, &cs);
    // With no test words every try is accepted.
    let tests = if x[0] == 4 { 0 } else { cs.len() };
    let mut r = Vec::new();
    r.push(try_key(&cx, &x[2..2 + HW]) as u64);
    match publish::publish(&cx, &st, &cs[..tests], GAUSS_B_P192T, &x[9..9 + HW], &words(x[2], 24000), &words(x[3], n[2]), &words(x[4], n[3]), &words(x[5], n[4])) {
        Some(p) => {
            r.extend_from_slice(&[n[1] as u64, sum(&p.pk)]);
            r.extend_from_slice(&p.key.kid);
            let mut i = 0;
            while i < p.entries.len() {
                r.extend_from_slice(&[sum(&p.entries[i].0), p.entries[i].1[0], p.entries[i].1[5], p.entries[i].1[16]]);
                i += 1;
            }
        }
        None => r.push(0),
    }
    r
}

/// runs: 1
pub fn kinds(x: &[u64; 16]) -> Vec<u64> {
    let mut r = Vec::new();
    r.push(is_public(&[0; 4]) as u64);
    let mut k = 0;
    while k < 255 {
        r.push(is_public(&[0, 0, 0, 0, k]) as u64);
        k += 1;
    }
    // Every try fails.
    r.extend_from_slice(&unsigned(&draw::gauss(&[0], 2, 1, &alloc::vec![x[0] | 1; 4096])));
    r
}
