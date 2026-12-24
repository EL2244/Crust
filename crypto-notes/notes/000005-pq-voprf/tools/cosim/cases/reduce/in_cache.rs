use super::*;
use sylvanite_core::params::DIGEST_BYTES;
use crate::cosim::aid::*;
use crate::cosim::walk::put_act;
use sylvanite_core::suites::toy;

fn go(cx: &Ctx, p: CachePhase, op: u8, msg: Msg, out: &mut Vec<u64>) -> CachePhase {
    let (q, a) = step(cx, p, op, msg, Vec::new());
    put_act(&a, out);
    q
}

/// runs: 1
pub fn caching(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(12));
    let (pk, _) = keys(&cx, x[0]);
    let req = request(&cx, &key_of(&cx, &pk), &[], x[1]);
    let mut out = Vec::new();
    let dead = go(&cx, CachePhase::Fresh, 0, m1(&[]), &mut out);
    go(&cx, dead, 0, m1(&[]), &mut out);
    let mut p = go(&cx, CachePhase::Fresh, 0, m1(&pk), &mut out);
    p = go(&cx, p, 255, Vec::new(), &mut out);
    p = go(&cx, p, 8, m1(&[1]), &mut out);
    p = go(&cx, p, 4, Vec::new(), &mut out);
    p = go(&cx, p, 5, m2(&[], &[1]), &mut out);
    p = go(&cx, p, 5, m2(&[], &alloc::vec![0; 1048576]), &mut out);
    p = go(&cx, p, 5, m2(&[], &req), &mut out);
    p = go(&cx, p, 0, Vec::new(), &mut out);
    p = go(&cx, p, 5, m2(&[], &req), &mut out);
    p = go(&cx, p, 0, m1(&[7]), &mut out);
    p = go(&cx, p, 5, m2(&[], &req), &mut out);
    p = go(&cx, p, 5, m2(&[], &req[..req.len() - 8]), &mut out);
    p = go(&cx, p, 7, m3(&[], &[1], &[2]), &mut out);
    p = go(&cx, p, 7, m3(&[], &[1], &[2; DIGEST_BYTES]), &mut out);
    go(&cx, p, 0, m1(&[]), &mut out);
    out.push(shared(&[]) as u64);
    out
}
