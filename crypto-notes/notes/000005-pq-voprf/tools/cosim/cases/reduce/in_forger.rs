use super::*;
use sylvanite_core::params::{DIGEST_BYTES, HW, REF_LEN};
use crate::cosim::aid::*;
use crate::cosim::forger_steps::*;
use crate::cosim::walk::put_act;
use crate::dummy::reference;
use sylvanite_core::suites::toy;

fn told(ok: bool) -> Msg {
    reply(Vec::new(), None, None, ok)
}

fn answer_of(a: &[u8]) -> Msg {
    reply(Vec::new(), Some(a.to_vec()), None, false)
}

/// Key 0 is pk, key 1 is malformed and has the same reference, key 2 was not made.
fn opened(cx: &Ctx, pk: &[u8], r: &[u8], out: &mut Vec<u64>) -> ForgerPhase {
    let mut p = go(cx, ForgerPhase::Fresh, 0, Vec::new(), out);
    p = go(cx, p, 0, reply(Vec::new(), Some(pk.to_vec()), Some(r.to_vec()), false), out);
    p = go(cx, p, 0, reply(Vec::new(), Some(Vec::new()), Some(r.to_vec()), false), out);
    go(cx, p, 0, answer_of(&[]), out)
}

fn state(p: ForgerPhase) -> St {
    let ForgerPhase::Ready(s) = p else { panic!() };
    s
}

fn h2(r: &[u8], t: &[u8], x: &[u8]) -> Msg {
    m1(&absorbed(r[0], 2, &r[1..], t, x, &[]))
}

/// The books, without keys that work.
/// runs: 2
pub fn forging(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(12));
    let r = reference(&cx, &[x[0]; HW]);
    let (n0, n1, n9, long) = (num(0), num(1), num(9), alloc::vec![1u8; 65535]);
    let mut out = Vec::new();
    let mut p = opened(&cx, &[], &r, &mut out);
    p = more(&cx, p, 1, h2(&r, &[], &[1]), told(true), 1, &mut out);
    p = go(&cx, p, 1, m1(&[1]), &mut out);
    p = go(&cx, p, 4, m1(&n0), &mut out);
    more(&cx, p, 255, Vec::new(), Vec::new(), 2, &mut out);
    p = opened(&cx, &[], &r, &mut out);
    p = go(&cx, p, 2, Vec::new(), &mut out);
    p = go(&cx, p, 2, m2(&[1], &[2]), &mut out);
    p = go(&cx, p, 2, m2(&[1], &[2]), &mut out);
    p = go(&cx, p, 2, Vec::new(), &mut out);
    p = go(&cx, p, 1, m1(&[1]), &mut out);
    p = go(&cx, p, 1, h2(&[12; REF_LEN], &[], &[1]), &mut out);
    p = more(&cx, p, 1, h2(&r, &[], &[1]), told(false), 1, &mut out);
    p = more(&cx, p, 1, h2(&r, &long, &[1]), told(true), 1, &mut out);
    p = more(&cx, p, 1, h2(&r, &[], &long), told(true), 1, &mut out);
    p = more(&cx, p, 5, m3(&n0, &[], &[1]), told(false), 1, &mut out);
    p = more(&cx, p, 5, m3(&n0, &[], &[1]), answer_of(&[2]), 1, &mut out);
    p = more(&cx, p, 5, m3(&n0, &[], &[1]), answer_of(&[2]), 1, &mut out);
    p = go(&cx, p, 5, m3(&n9, &[], &[1]), &mut out);
    p = more(&cx, p, 1, h2(&r, &[], &[1]), told(true), 2, &mut out);
    p = more(&cx, p, 1, h2(&r, &[], &[1]), told(true), 2, &mut out);
    p = more(&cx, p, 6, m3(&n0, &[], &[1]), Vec::new(), 1, &mut out);
    p = go(&cx, p, 6, m3(&n0, &[1], &[1]), &mut out);
    p = go(&cx, p, 6, m3(&n9, &[], &[1]), &mut out);
    p = more(&cx, p, 7, m4(&n0, &[], &[3], &[0; DIGEST_BYTES]), Vec::new(), 1, &mut out);
    p = more(&cx, p, 7, m4(&n9, &[], &[3], &[0; DIGEST_BYTES]), Vec::new(), 1, &mut out);
    p = go(&cx, p, 3, m1(&n9), &mut out);
    p = more(&cx, p, 3, m1(&n1), m1(&[5]), 1, &mut out);
    p = more(&cx, p, 4, m1(&n1), m1(&[6]), 1, &mut out);
    p = go(&cx, p, 8, m2(&n9, &[]), &mut out);
    p = go(&cx, p, 9, m2(&n9, &[]), &mut out);
    p = go(&cx, p, 9, m2(&n1, &[]), &mut out);
    p = go(&cx, p, 10, m2(&n9, &[]), &mut out);
    p = go(&cx, p, 11, Vec::new(), &mut out);
    let s = state(opened(&cx, &[], &r, &mut out));
    out.push(verdict(&cx, &s, &m2(&n0, &[]), Vec::new()) as u64);
    let s = session(s, n0.clone(), None, 0);
    out.push(verdict(&cx, &s, &m2(&n0, &[]), Vec::new()) as u64);
    put_act(&rest(s, Vec::new(), 5).1, &mut out);
    out.push(get(&named(Trie::Empty, 0, &idle()), &[]).is_some() as u64);
    out.push(get(&enliven(Trie::Empty, 0, &answer_of(&[])), &n0).is_some() as u64);
    p = more(&cx, p, 1, h2(&r, &[], &[2]), told(true), 1, &mut out);
    more(&cx, p, 255, Vec::new(), Vec::new(), 3, &mut out);
    p = opened(&cx, &[], &r, &mut out);
    p = go(&cx, p, 2, Vec::new(), &mut out);
    p = more(&cx, p, 3, m1(&n0), m1(&[5]), 1, &mut out);
    more(&cx, p, 1, h2(&r, &[], &[1]), told(true), 2, &mut out);
    out
}

fn copy_of(d: &Dummy) -> Dummy {
    Dummy { kid: d.kid, info: d.info.clone(), ct: d.ct.clone(), z: d.z.clone() }
}

/// Simulated clients: whole sessions, started ones, and those that fail.
/// runs: 3, counted
pub fn simulating(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(0x80));
    let (pk, _) = keys(&cx, x[1]);
    let key = key_of(&cx, &pk);
    let r = reference(&cx, &key.kid);
    let n0 = num(0);
    let mut out = Vec::new();
    let mut p = opened(&cx, &pk, &r, &mut out);
    p = go(&cx, p, 2, Vec::new(), &mut out);
    let Some(tw) = prepare(&cx, &key, &[], &m1(&[]), 0) else { panic!() };
    if x[0] == 0 {
        p = more(&cx, p, 8, m4(&n0, &[], &[1], &[7]), Vec::new(), 5, &mut out);
        go(&cx, p, 9, m2(&n0, &[]), &mut out);
        return out;
    }
    let Some((req, d)) = blind(&cx, &key, &[], &tw) else { panic!() };
    let resp = answer(&cx, &d);
    if x[0] == 1 {
        p = more(&cx, p, 9, m3(&n0, &[], &[7]), Vec::new(), 2, &mut out);
        p = go(&cx, p, 5, m3(&n0, &[], &req), &mut out);
        p = go(&cx, p, 5, m3(&n0, &[], &req[..req.len() - 8]), &mut out);
        p = more(&cx, p, 10, m2(&n0, &resp), Vec::new(), 2, &mut out);
        go(&cx, p, 10, m2(&n0, &resp), &mut out);
        return out;
    }
    let msg = m4(&n0, &[], &[0], &[7]);
    let good = reply(Vec::new(), None, Some(resp), false);
    p = go(&cx, ForgerPhase::Closing(state(p), msg.clone(), good, copy_of(&d), pick(&cx)), 0, Vec::new(), &mut out);
    p = go(&cx, ForgerPhase::Closing(state(p), msg.clone(), idle(), copy_of(&d), pick(&cx)), 0, Vec::new(), &mut out);
    p = go(&cx, ForgerPhase::Made(state(p), msg.clone(), true, renew(&cx, &key), 1, Vec::new(), d), 0, Vec::new(), &mut out);
    more(&Ctx::new(&toy(0x82)), ForgerPhase::Trying(state(p), msg, true, key, tw, 0), 0, Vec::new(), Vec::new(), 2, &mut out);
    out
}
