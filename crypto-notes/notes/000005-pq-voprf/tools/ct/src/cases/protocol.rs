use crate::{Case, Env};
use sylvanite_core::params::Suite;
use sylvanite_core::params::{DIGEST_BYTES, HW};
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::suites::{B192, P192T, V192, V192T};
use sylvanite_core::{client, keygen, server};

fn tag(s: &Suite) -> &'static [u8] {
    if s.tau == 2 { b"tag" } else { b"" }
}

/// A key without its proof, which these cases do not need: the first draw that passes k2.
fn keys(cx: &Ctx) -> server::ServerKey {
    let d = (0..).find_map(|i| keygen::draw(cx, &[i; HW]).filter(|d| keygen::k2(cx, d))).unwrap();
    let key = keygen::expand_key(cx, &[9; HW], d.a, d.body);
    server::ServerKey { key, st: d.st, ek: server::EvalKey { kid: [9; HW], k: d.k } }
}

fn generate(e: &mut Env, mut s: Suite) {
    s.pk.grind = 4;
    let (cx, seed) = (Ctx::new(&s), e.words());
    e.shown(|| keygen::generate(&cx, &seed).unwrap().1.split_off(2));
}

fn load(e: &mut Env) {
    let mut s = P192T;
    s.pk.grind = 4;
    let cx = Ctx::new(&s);
    let (_, mut sk) = keygen::generate(&cx, &[1; HW]).unwrap();
    e.valid(&mut sk[2..2 + DIGEST_BYTES]);
    let mut ek = server::put_ek(&cx, &e.run(|| server::load_sk(&cx, &sk)).unwrap().ek);
    e.valid(&mut ek[2 + DIGEST_BYTES..]);
    e.shown(|| server::load_ek(&cx, &ek).unwrap().k[0].v);
}

fn client_side(e: &mut Env, s: &Suite) {
    let cx = Ctx::new(s);
    let srv = keys(&cx);
    let (rnd, inputs) = (e.words(), e.secrets(20 * s.n_main, |x| x as u8).chunks(20).map(Vec::from).collect());
    let (request, st) = e.run(|| client::blind(&cx, &srv.key, tag(s), inputs, &rnd)).unwrap();
    sylvanite_ct::public_slice(&request);
    let response = server::blind_evaluate(&cx, &srv, tag(s), &request).unwrap();
    e.shown(|| client::finalize(&cx, &st, &response).unwrap());
}

fn server_side(e: &mut Env, s: &Suite) {
    let cx = Ctx::new(s);
    let mut srv = keys(&cx);
    let (request, _) = client::blind(&cx, &srv.key, tag(s), vec![vec![1]; s.n_main], &[1; HW]).unwrap();
    let input = e.secrets(20, |x| x as u8);
    e.valid(&mut srv.st);
    e.valid(&mut srv.ek.k);
    e.run(|| server::blind_evaluate(&cx, &srv, tag(s), &request)).unwrap();
    e.shown(|| server::evaluate(&cx, &srv.ek, tag(s), &input).unwrap());
}

pub fn cases() -> Vec<Case> {
    let c = |name, run| Case { name, run, timed: false };
    vec![
        c("keygen_p192t", (|e| generate(e, P192T)) as fn(&mut Env)),
        c("keygen_v192", |e| generate(e, V192)),
        c("keygen_v192t", |e| generate(e, V192T)),
        c("keygen_b192", |e| generate(e, B192)),
        c("client_p192t", |e| client_side(e, &P192T)),
        c("client_v192", |e| client_side(e, &V192)),
        c("server_p192t", |e| server_side(e, &P192T)),
        c("server_v192", |e| server_side(e, &V192)),
        c("load_keys_p192t", load),
        c("client_v192t", |e| client_side(e, &V192T)),
        c("client_b192", |e| client_side(e, &B192)),
        c("server_v192t", |e| server_side(e, &V192T)),
        c("server_b192", |e| server_side(e, &B192)),
    ]
}
