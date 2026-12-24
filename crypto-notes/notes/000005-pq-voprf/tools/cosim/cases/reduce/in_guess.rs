use super::*;
use sylvanite_core::params::HW;
use crate::cosim::aid::*;
use crate::cosim::walk::put_act;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::suites::toy;

fn go(id: u8, p: GuessPhase, op: u8, msg: Msg, w: &[u64], out: &mut Vec<u64>) -> GuessPhase {
    let (q, a) = step(id, 1, p, op, msg, w.to_vec());
    put_act(&a, out);
    q
}

/// runs: 1
pub fn guessing(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(0x80));
    let Some((sk, pk, _)) = make(0x80, &x[..HW]) else { panic!() };
    let req = request(&cx, &key_of(&cx, &pk), &[], x[6]);
    let Ok(s) = Server::load(0x80, &sk) else { panic!() };
    let Ok(y) = s.evaluate(&[1], &[]) else { panic!() };
    let (n0, n1) = (num(0), num(1));
    let mut out = Vec::new();
    let mut p = go(0x80, GuessPhase::Fresh, 0, m1(&[9]), &[], &mut out);
    p = go(0x80, p, 4, m1(&n1), &[], &mut out);
    p = go(0x80, p, 2, m2(&[1], &[2]), &[], &mut out);
    p = go(0x80, p, 0, Vec::new(), &x[..HW], &mut out);
    p = go(0x80, p, 2, Vec::new(), &[], &mut out);
    p = go(0x80, p, 2, m2(&[1], &[2]), &[], &mut out);
    p = go(0x80, p, 2, Vec::new(), &[], &mut out);
    p = go(0x81, p, 0, Vec::new(), &x[..HW], &mut out);
    p = go(0x80, p, 6, Vec::new(), &[], &mut out);
    p = go(0x80, p, 8, Vec::new(), &[], &mut out);
    p = go(0x80, p, 11, m1(&[4]), &[], &mut out);
    p = go(0x80, p, 4, m1(&n1), &[], &mut out);
    p = go(0x80, p, 0, m1(&[5]), &[], &mut out);
    p = go(0x80, p, 3, m1(&n1), &[], &mut out);
    p = go(0x80, p, 3, m1(&n0), &[], &mut out);
    p = go(0x80, p, 4, m1(&n0), &[], &mut out);
    p = go(0x80, p, 5, m3(&n0, &[], &req), &[], &mut out);
    p = go(0x80, p, 5, m3(&n0, &[], &[]), &[], &mut out);
    p = go(0x80, p, 7, m4(&n0, &[], &[1], &y), &[], &mut out);
    go(0x81, p, 3, m1(&n0), &[], &mut out);
    sums(&own(0x80, &sk, &pk, 3, &Vec::new()), &mut out);
    sums(&own(0x80, &sk, &pk, 7, &m4(&n0, &[], &[1], &y)), &mut out);
    sums(&own(0x80, &[], &pk, 7, &Vec::new()), &mut out);
    out.push(tested(0x80, &[], &Vec::new()) as u64);
    out.push(test(0, &s, &m4(&n0, &[], &[1], &y)) as u64);
    out
}
