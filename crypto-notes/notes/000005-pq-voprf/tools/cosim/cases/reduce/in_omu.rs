use super::*;
use sylvanite_core::params::HW;
use crate::cosim::walk::put_act;
use crate::dummy::renew;
use sylvanite_core::client;
use sylvanite_core::cosim::util::{below, words as random};
use sylvanite_core::phash::{output, point};
use sylvanite_core::suites::toy;

fn go(cf: &Conf, cx: &Ctx, p: Phase, op: u8, msg: &[Vec<u8>], out: &mut Vec<u64>) -> Phase {
    let (q, a) = step(cf, cx, p, op, msg.to_vec(), Vec::new());
    put_act(&a, out);
    q
}

/// Serves draws, marks and puts until the machine answers.
fn serve(cf: &Conf, cx: &Ctx, p0: Phase, a0: Act, out: &mut Vec<u64>) -> Phase {
    let (mut p, mut a) = (p0, a0);
    let mut more = true;
    while more {
        put_act(&a, out);
        let n = match a {
            Act::Draw(n, _) => if n < 16384 { n } else { 99 },
            _ => 0,
        };
        more = !matches!(a, Act::Return(_));
        if more {
            let (q, b) = step(cf, cx, p, 0, Vec::new(), random(out.len() as u64, n));
            p = q;
            a = b;
        }
    }
    p
}

fn server(p: Phase) -> Server {
    let Phase::Ready(s) = p else { panic!() };
    s
}

/// A call that asks for one symbol.
fn asked(cf: &Conf, cx: &Ctx, sv: Server, op: u8, msg: &[Vec<u8>], out: &mut Vec<u64>) -> Phase {
    let k0 = sv.k0;
    let (p, a) = step(cf, cx, Phase::Ready(sv), op, msg.to_vec(), Vec::new());
    put_act(&a, out);
    let m = match a {
        Act::Ask(m) => one(symbol(cx, &k0, &m[0])),
        Act::Echo(m) => m,
        _ => panic!(),
    };
    go(cf, cx, p, 0, &m, out)
}

fn value(cx: &Ctx, sv: &Server, x: &[u8]) -> Vec<u8> {
    let Ok(p) = point(cx, &sv.s.key.kid, &[], x) else { panic!() };
    let mut y = Vec::new();
    words_to_bytes(&output(cx, &sv.s.key.kid, &[], x, &cx.chi(&cx.fc.add(&sv.k0, &p))), &mut y);
    y
}

/// runs: 3, counted
pub fn unforgeable(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy(12));
    let cf = Conf { kind: x[0] as u8, col: 0, cs: Vec::new(), bits: 2 };
    let mut out = Vec::new();
    let o = &mut out;
    let (p0, a0) = step(&cf, &cx, Phase::Fresh, 0, Vec::new(), below(x[1], [512, 1024, 0][x[0] as usize], cx.s.q));
    let sv = server(serve(&cf, &cx, p0, a0, o));
    let Ok((req, _)) = client::blind(&cx, &renew(&cx, &sv.s.key), &[], one([1].to_vec()), &[x[2]; HW]) else { panic!() };
    let (y1, y2) = (value(&cx, &sv, &[1]), value(&cx, &sv, &[2]));
    let mut p = go(&cf, &cx, Phase::Ready(sv), 1, &[[1].to_vec()], o);
    p = go(&cf, &cx, p, 2, &[Vec::new(), [1].to_vec()], o);
    p = asked(&cf, &cx, server(p), 2, &[Vec::new(), req], o);
    p = asked(&cf, &cx, server(p), 3, &[Vec::new(), [1].to_vec(), y1.clone()], o);
    p = asked(&cf, &cx, server(p), 3, &[Vec::new(), [1].to_vec(), y2.clone()], o);
    p = go(&cf, &cx, p, 3, &[Vec::new(), [1].to_vec(), [1].to_vec()], o);
    p = go(&cf, &cx, p, 3, &[[1].to_vec(), [1].to_vec(), y1.clone()], o);
    p = go(&cf, &cx, p, 4, &[Vec::new()], o);
    p = go(&cf, &cx, p, 6, &[], o);
    p = asked(&cf, &cx, server(p), 5, &[[1].to_vec(), y1.clone()], o);
    p = asked(&cf, &cx, server(p), 5, &[[2].to_vec(), if x[0] == 0 { y1.clone() } else { y2 }], o);
    p = go(&cf, &cx, p, 6, &[], o);
    p = go(&cf, &cx, p, 5, &[[3].to_vec(), y1], o);
    o.push(server(p).right as u64);
    out
}

/// Key generation that fails, and a key proof that cannot be simulated.
/// runs: 2, counted
pub fn dead(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&toy([0x81, 0x86][x[0] as usize]));
    let cf = Conf { kind: 2, col: 0, cs: Vec::new(), bits: 2 };
    let st = key_prf(&cx, &random(x[1], words_prf(&cx)));
    let mut out = Vec::new();
    let p = serve(&cf, &cx, if x[0] == 0 { Phase::Marked(st, 2) } else { Phase::Undone(st) }, Act::Mark, &mut out);
    go(&cf, &cx, p, 1, &[], &mut out);
    out
}
