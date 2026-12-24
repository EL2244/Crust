use super::*;
use sylvanite_core::params::HW;
use sylvanite_core::params::DIGEST_BYTES;
use crate::cosim::walk::put_act;
use crate::dummy::answer;
use sylvanite_core::keygen::{generate, shorten};
use sylvanite_core::phash::tweak;
use sylvanite_core::suites::toy;

fn go(cx: &Ctx, p: VictimPhase, op: u8, msg: &[Vec<u8>], out: &mut Vec<u64>) -> VictimPhase {
    let (q, a) = step(cx, p, op, msg.to_vec(), Vec::new());
    put_act(&a, out);
    q
}

fn call(cx: &Ctx, p: VictimPhase, op: u8, msg: &[Vec<u8>], out: &mut Vec<u64>) -> VictimPhase {
    let q = go(cx, p, op, msg, out);
    go(cx, q, 0, &[], out)
}

/// A call and the step after it.
fn twice(cx: &Ctx, p: VictimPhase, op: u8, msg: &[Vec<u8>], out: &mut Vec<u64>) -> VictimPhase {
    let q = call(cx, p, op, msg, out);
    go(cx, q, 0, &[byte(op)], out)
}

fn held(p: VictimPhase) -> Held {
    let VictimPhase::Ready(s) = p else { panic!() };
    s
}

fn honest(cx: &Ctx, s: &Held, j: &[u8]) -> Vec<u8> {
    let Some(Some(d)) = get(&s.sessions, j) else { panic!() };
    answer(cx, d)
}

/// runs: 1
pub fn victim(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(12));
    let Ok((pk, _)) = generate(&cx, &[x[0]; HW]) else { panic!() };
    let Ok(sh) = shorten(&cx, &pk) else { panic!() };
    let Some(key) = load(&cx, &pk) else { panic!() };
    let r = reference(&cx, &key.kid);
    let mut out = Vec::new();
    let o = &mut out;
    let mut p = go(&cx, VictimPhase::Fresh, 0, &[], o);
    p = call(&cx, p, 12, &[num(0)], o);
    p = call(&cx, p, 15, &[pk.clone(), r.clone()], o);
    p = call(&cx, p, 15, &[byte(1)], o);
    p = call(&cx, p, 16, &[sh.clone(), r], o);
    p = call(&cx, p, 16, &[sh, byte(1)], o);
    p = twice(&cx, p, 17, &[num(0), Vec::new()], o);
    p = call(&cx, p, 11, &[byte(5)], o);
    p = call(&cx, p, 11, &[byte(6)], o);
    p = twice(&cx, p, 12, &[num(0), Vec::new()], o);
    p = twice(&cx, p, 13, &[num(0), Vec::new()], o);
    p = twice(&cx, p, 14, &[num(0), Vec::new()], o);
    p = twice(&cx, p, 5, &[num(0)], o);
    p = call(&cx, p, 17, &[num(0), byte(1)], o);
    p = call(&cx, p, 17, &[num(9), Vec::new()], o);
    p = call(&cx, p, 18, &[num(9), Vec::new()], o);
    p = call(&cx, p, 19, &[], o);
    let s = held(p);
    let resp = honest(&cx, &s, &num(0));
    p = twice(&cx, VictimPhase::Ready(s), 18, &[num(0), resp.clone()], o);
    p = call(&cx, p, 18, &[num(0), resp.clone()], o);
    p = go(&cx, VictimPhase::Picked(held(p), [num(0), resp].to_vec(), pick(&cx)), 0, &[], o);
    let Ok(tw) = tweak(&cx, &key.kid, &[]) else { panic!() };
    p = go(&cx, VictimPhase::Trying(held(p), [num(9), Vec::new()].to_vec(), tw, 0), 0, &[], o);
    p = go(&cx, p, 0, &[], o);
    p = go(&cx, p, 0, &[], o);
    o.push(held(p).starts as u64);
    out
}

/// runs: 1
pub fn routed(_x: &[u64; 16]) -> Vec<u64> {
    let mut out = [shared(&[2; 7]) as u64, shared(&[2; 8]) as u64, shared(&[3; 8]) as u64].to_vec();
    let mut k = 0x16;
    while k < 0x49 {
        out.push(shared(&[k; 24 + DIGEST_BYTES]) as u64);
        k += 1;
    }
    out
}
