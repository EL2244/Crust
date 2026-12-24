use super::sc::keygen;
use super::sc::nizk::{client_prove, client_verify};
use super::sc::nizk_stmt::forward;
use super::sc::params::Suite;
use super::sc::params::HW;
use super::sc::params_ctx::Ctx;
use super::sc::suites::{B192, V192};
use crate::{Case, Run, sum, words};

/// A key, a short witness and the ciphertext it encrypts to without noise.
fn instance(cx: &Ctx, small: &[u64]) -> (Vec<Vec<Vec<u64>>>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>) {
    let (z, p) = (&cx.rg.zq, &cx.pa);
    let d = keygen::draw(cx, &[1; HW]).unwrap();
    let key = keygen::expand_key(cx, &[9; HW], d.a, d.body).mx;
    let (w, y) = small.split_at(p.nw);
    let mw = forward(z, &cx.rg.ntt, &p.shape, &key, &cx.tinv, &cx.tinv, w);
    let (u, tv) = mw.split_at(cx.s.cts * cx.s.n * cx.s.deg);
    let mut v = tv.to_vec();
    cx.rg.ntt_vec(&mut v);
    let mut v = cx.rg.scale(&cx.tinv, &v);
    cx.rg.intt_vec(&mut v);
    (key, u.to_vec(), v, w.to_vec(), y.to_vec())
}

/// The prover's time includes grinding for one fixed transcript.
fn step(s: &Suite, prove: bool) -> Run {
    let cx = Ctx::new(s);
    let small: Vec<u64> = words(cx.pa.nw + s.j1 + s.j2, 1).iter().map(|x| x & 15).collect();
    let (key, u, v, w, y) = instance(&cx, &small);
    let m = u128::MAX >> 1;
    let pf = client_prove(&cx.rg.zq, &cx.rg.ntt, &cx.pa, &key, &cx.th, &cx.tinv, &cx.th, &[1; HW], &u, &v, &w, &y, m, m, &[2; HW]).unwrap();
    Box::new(move || {
        let (z, t) = (&cx.rg.zq, &cx.rg.ntt);
        if prove {
            sum(&client_prove(z, t, &cx.pa, &key, &cx.th, &cx.tinv, &cx.th, &[1; HW], &u, &v, &w, &y, m, m, &[2; HW]).unwrap())
        } else {
            assert!(client_verify(z, t, &cx.pa, &key, &cx.th, &cx.tinv, &cx.th, &[1; HW], &u, &v, &pf));
            1
        }
    })
}

pub const CASES: &[Case] = &[
    ("nizk V192 prove", || step(&V192, true)),
    ("nizk V192 verify", || step(&V192, false)),
    ("nizk B192 prove", || step(&B192, true)),
    ("nizk B192 verify", || step(&B192, false)),
];
