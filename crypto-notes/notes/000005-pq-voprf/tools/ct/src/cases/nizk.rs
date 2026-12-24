use crate::{Case, Env};
use sylvanite_core::keygen;
use sylvanite_core::nizk::client_prove;
use sylvanite_core::nizk_stmt::forward;
use sylvanite_core::params::Suite;
use sylvanite_core::params::HW;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::suites::{P192T, V192, V192T};
use sylvanite_ct::public_slice;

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

fn client(e: &mut Env, mut s: Suite) {
    (s.client.log_d, s.client.grind) = (10, 4);
    let cx = Ctx::new(&s);
    let small = e.secrets(cx.pa.nw + s.j1 + s.j2, |x| x & 15);
    let (key, u, v, w, y) = instance(&cx, &small);
    public_slice(&u);
    public_slice(&v);
    let seed = e.words();
    let m = u128::MAX >> 1;
    e.run(|| client_prove(&cx.rg.zq, &cx.rg.ntt, &cx.pa, &key, &cx.th, &cx.tinv, &cx.th, &[1; HW], &u, &v, &w, &y, m, m, &seed)).unwrap();
}

fn key(e: &mut Env, mut s: Suite) {
    (s.pk.log_d, s.pk.grind) = (10, 4);
    let (cx, seed) = (Ctx::new(&s), e.words());
    e.shown(|| keygen::generate(&cx, &seed).unwrap().1.split_off(2));
}

pub fn cases() -> Vec<Case> {
    let c = |name, run| Case { name, run, timed: false };
    vec![
        c("nizk_client_v192", (|e| client(e, V192)) as fn(&mut Env)),
        c("nizk_key_p192t", |e| key(e, P192T)),
        c("nizk_key_v192t", |e| key(e, V192T)),
    ]
}
