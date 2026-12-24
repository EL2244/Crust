//! books.
use sylvanite_core::params::{DIGEST_BYTES, HW};
use crate::books::*;
use crate::cosim::aid::*;
use crate::cosim::walk::sum;
use crate::trie::{set, Trie};
use alloc::vec::Vec;
use sylvanite_core::cosim::util::bytes;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::suites::toy;

fn parsed(cx: &Ctx, b: &[u8], out: &mut Vec<u64>) {
    match parse(cx, b) {
        Some((r, t, x)) => out.extend_from_slice(&[sum(&r), sum(&t), sum(&x)]),
        None => out.push(0),
    }
}

/// runs: 2
pub fn ledgers(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(12));
    let b = absorbed(12, 2, &bytes(x[0], DIGEST_BYTES), &[1], &[2, 3], &[4]);
    let mut out = Vec::new();
    let cuts = [0, 9, 20, 18 + DIGEST_BYTES, 27 + DIGEST_BYTES, 36 + DIGEST_BYTES, b.len() - 1, b.len()];
    let mut i = 0;
    while i < 8 {
        parsed(&cx, &b[..cuts[i]], &mut out);
        i += 1;
    }
    parsed(&cx, &with(&b, 4, 3), &mut out);
    parsed(&cx, &join(&b, &[0]), &mut out);
    parsed(&cx, &absorbed(12, 2, &[1], &[], &[], &[]), &mut out);
    out.push(sum(&req_id(&cx, &[1], &[2])));
    out.push(sum(&req_id(&cx, &[1], &bytes(x[1], 1100))));
    let (t, a) = rand(Trie::Empty, pair(&[1], &[2]), &x[..HW]);
    let (_, c) = rand(t, pair(&[1], &[2]), &x[HW..2 * HW]);
    out.extend_from_slice(&[sum(&a), sum(&c)]);
    out.push(member(&set(Trie::Empty, a.clone(), true), &a) as u64 + 2 * member(&Trie::Empty, &a) as u64);
    out.push(count(&set(Trie::Empty, a.clone(), 5), &a) as u64 + count(&Trie::Empty, &a) as u64);
    out
}
