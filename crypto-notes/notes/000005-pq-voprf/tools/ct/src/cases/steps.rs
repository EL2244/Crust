//! The steps of the protocol and of the provers between public decisions. These can be timed. The provers (`small`) and Finalize of B192 run below the sizes of the suites.
use crate::{Case, Env};
use sylvanite::{Evaluator, P192T as ApiP, V192 as ApiV};
use sylvanite_core::linalg::to_ntt;
use sylvanite_core::nizk_decs::{commit, degree_test, open_columns};
use sylvanite_core::nizk_vec::{cut, kacc_finish, kacc_mac, kacc_new, kv_fold, kv_sub};
use sylvanite_core::params::{DIGEST_BYTES, FP_BYTES, HW, Suite};
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::suites::COS_T;
use sylvanite_core::suites::{B192, P192T, V192, V192T};
use sylvanite_core::{client, keygen, nizk, nizk_a, nizk_b, nizk_pk, nizk_proj, nizk_stmt, ntt, server, wire};
use sylvanite_core::sample::{coset, coset_words};

fn ctx(e: &mut Env, s: &Suite) -> &'static Ctx {
    e.kept("ctx", |_| Ctx::new(s))
}

fn tag(s: &Suite) -> &'static [u8] {
    if s.tau == 2 { b"tag" } else { b"" }
}

fn shown(e: &mut Env, cx: &Ctx, name: &'static str, n: usize) -> &'static [u64] {
    e.kept::<Vec<u64>>(name, |e| e.publics(n, |x| cx.rg.zq.reduce(x)))
}

/// BlindEvaluate after the proof is checked. With `flat`, seed 0 makes all phases equal, as a client could try by guessing the key.
fn answer(e: &mut Env, s: &Suite, flat: bool) {
    let cx = ctx(e, s);
    let (u, zero) = (shown(e, cx, "u", s.cts * cx.len_n()), vec![0; s.cts * cx.len_m()]);
    let v = if flat { &zero } else { shown(e, cx, "v", zero.len()) };
    let (st, ct) = (e.values(cx, s.m * cx.len_n()), vec![7; 8 * wire::ct_words(cx)]);
    e.shown(|| server::respond(cx, &[9; HW], tag(s), &ct, &server::decrypt(cx, &st, u, v)));
}

/// Evaluate and the test of an output, through the interface.
fn evaluate<S: sylvanite::Suite>(e: &mut Env) {
    let cx = ctx(e, S::PARAMS);
    let mut ek = wire::header(cx);
    ek.extend([9; DIGEST_BYTES]);
    wire::put_fps(cx, &e.field(cx, cx.s.tau), &mut ek);
    let (ev, x, out) = (Evaluator::<S>::from_bytes(&ek).unwrap(), e.secrets(20, |x| x as u8), e.secrets(DIGEST_BYTES, |x| x as u8));
    let (y, _) = e.run(|| (ev.evaluate(&x, tag(&cx.s)).unwrap(), ev.verify(&x, tag(&cx.s), &out)));
    e.show(y.as_bytes())
}

/// Finalize of a response whose check hash, if it has one, is wrong.
fn finalize(e: &mut Env, s: &Suite) {
    let cx = ctx(e, s);
    let response = e.kept("response", |_| {
        let mut r = Vec::new();
        wire::put_fps(cx, &cx.chi_all(&vec![cx.fc.from_wide(&[3]); s.n_main]), &mut r);
        r.resize(wire::response_len(cx), 1);
        r
    });
    let (inputs, n) = ((0..s.n_main).map(|_| e.secrets(20, |x| x as u8)).collect(), s.n_main as u64 + 1);
    let (src, blind) = (e.secrets(s.slots, |x| ((x >> 32) * n >> 32) as u32), e.field(cx, s.slots));
    let st = client::State { kid: [9; HW], info: tag(s).into(), inputs, src, blind, ct: vec![7; 8 * wire::ct_words(cx)] };
    let out = e.run(|| client::finalize(cx, &st, response));
    assert_eq!(out.is_ok(), response.len() == s.n_main * FP_BYTES);
    e.show(&out.unwrap_or_default())
}

/// What Blind draws from its seed and inputs.
fn draw(e: &mut Env, s: &Suite) {
    let cx = ctx(e, s);
    let (sigma, inputs) = (e.words(), vec![e.secrets(20, |x| x as u8)]);
    let (_, w, _) = e.run(|| {
        let w = client::gaussian_blocks(cx, &s.lad_w, 1, &sigma, cx.len_m());
        let seed = client::hedge(cx, &sigma, &[9; HW], tag(s), &inputs);
        (client::sources(cx, &seed), cx.slots(&w), client::inverse_points(cx, &[9; HW], tag(s), &inputs))
    });
    e.show(&w)
}

/// The lattice point for one slot. A dummy slot has the value zero.
fn slot(e: &mut Env) {
    let (cx, s) = (ctx(e, &V192), &V192);
    let (mu, steps, mut k) = (e.field(cx, 1), &s.lad_beta.steps[..s.lad_beta.len], vec![0; s.d]);
    let coins = e.secrets(coset_words(steps, s.d), |x| x);
    e.shown(|| {
        let c = cx.sl.centre(&cx.fc, &mu[0]);
        coset(steps, s.kappa_beta, &c, &coins, &mut k);
        cx.sl.lift_with(&c, &k)
    });
}

/// The suite with 2^9 leaves in the client's proof and one batching repetition in the key proof.
fn small(e: &mut Env, mut s: Suite) -> &'static Ctx {
    (s.client.log_d, s.pk.rho) = (9, 1);
    ctx(e, &s)
}

/// The commitment to the rows of the client's proof.
fn committed(e: &mut Env, s: Suite) {
    let cx = small(e, s);
    let (z, p) = (&cx.rg.zq, &cx.pa);
    let roots = e.kept("roots", |_| ntt::roots(z, p.decs.logn as usize, p.decs.psi));
    let (w, y, coins) = (e.values(cx, p.nw), e.values(cx, s.j1 + s.j2), e.values(cx, nizk_a::coins_a(p)));
    let tree = e.run(|| commit(z, &p.decs, roots, &nizk_a::rows_a(z, p, &w, &y, &coins)));
    e.show(&tree[1])
}

/// The relation, the projections, the degree test, a round of the sumcheck and the openings, under fixed challenges.
fn client_rounds(e: &mut Env, s: Suite) {
    let cx = small(e, s);
    let (z, p, d) = (&cx.rg.zq, &cx.pa, &cx.pa.decs);
    let key = e.kept("key", |_| keygen::draw(cx, &[1; HW]).map(|d| keygen::expand_key(cx, &[9; HW], d.a, d.body).mx).unwrap());
    let (r, gm) = (shown(e, cx, "r", p.p2.rows / 4 * (p.p2.cols / 8)), e.kept("gm", |e| cut(&e.publics(d.eta * d.nr, |x| z.reduce(x)), 0, d.eta, d.nr)));
    let (w, rows) = (e.values(cx, p.nw), cut(&e.values(cx, (d.nr + d.eta) * d.d1), 0, d.nr + d.eta, d.d1));
    let (u, ..) = e.run(|| {
        let mut all = w.clone();
        all.extend(nizk_stmt::forward(z, &cx.rg.ntt, &p.shape, key, &cx.tinv, &cx.tinv, &w));
        let u = nizk_proj::z_shift(z, p.p2.zb, &nizk_proj::project(z, &p.p2, r, &nizk_proj::gather(z, &p.p2.segs, &all)));
        let cube = nizk_a::cube_w(p, &nizk_a::slots(p.mu, p.m), &rows);
        let (diff, mut acc) = (kv_sub(z, &cube[cube.len() - 1], &cube[0]), kacc_new(p.e, p.k));
        kacc_mac(z, &mut acc, &vec![cx.tinv[..p.k].to_vec(); p.e], &diff);
        let folded = kv_fold(z, &cut(&cx.tinv, 0, p.e, p.e), &cube[0], &diff, p.k);
        (u, kacc_finish(z, p.e, p.beta, &acc), folded, degree_test(z, d, gm, &rows), open_columns(z, d, &rows, &[3, 77]))
    });
    e.show(&u)
}

/// The rows and the quotients of the key proof, under fixed challenges.
fn key_rounds(e: &mut Env, s: Suite) {
    let cx = small(e, s);
    let z = &cx.rg.zq;
    let p = e.kept("pk", |_| nizk::params_pk(&cx.s, z, &COS_T));
    let terms = (p.b.m + p.b.quad.len()) * p.b.k;
    let co = e.kept("co", |e| cut(&e.publics(p.b.rho * terms, |x| z.reduce(x)), 0, p.b.rho, terms));
    let (w, coins) = (e.values(cx, p.b.m * p.b.k), e.values(cx, nizk_b::coins_b(&p.b)));
    e.shown(|| nizk_b::q_polys(z, &p.b, &nizk_b::rows_b(z, &p.b, &w, &coins), co));
}

/// The range tests of the key proof, on values that pass them, and of loading a key, on a secret that does not fit the public key.
fn key_tests(e: &mut Env, s: Suite) {
    let cx = small(e, s);
    let z = &cx.rg.zq;
    let p = e.kept("pk", |_| nizk::params_pk(&cx.s, z, &COS_T));
    let key = e.kept("key", |_| keygen::draw(cx, &[1; HW]).unwrap());
    let mut short = |n| to_ntt(&cx.rg, &e.secrets(n, |x| (x & x >> 1 & 1) as i8 - (x >> 2 & x >> 3 & 1) as i8).iter().map(|&x| x as i64).collect::<Vec<_>>());
    let (xs, st, et) = (cut(&short(p.nel * s.deg), 0, p.nel, s.deg), short(key.st.len()), short(key.et.len()));
    let y = e.values(cx, s.pk.jg);
    let body = wire::Body { rho: key.body.rho, b: vec![], u: key.body.u.clone(), v: key.body.v.clone() };
    let d = keygen::Draw { a: vec![], body, st, et, wit: vec![], k: e.field(cx, s.tau) };
    let (w, fits, lifts) = e.run(|| (nizk_pk::pk_witness(z, &cx.rg.ntt, p, &xs, &y), keygen::k2(cx, &d), keygen::lifts(cx, &d.k)));
    assert!(w.is_some() && !fits);
    e.show(&lifts)
}

pub fn cases() -> Vec<Case> {
    let c = |name, run| Case { name, run, timed: true };
    vec![
        c("step_answer_p192t", (|e| answer(e, &P192T, false)) as fn(&mut Env)),
        c("step_answer_v192", |e| answer(e, &V192, false)),
        c("step_flat_p192t", |e| answer(e, &P192T, true)),
        c("step_flat_v192", |e| answer(e, &V192, true)),
        c("step_evaluate_p192t", evaluate::<ApiP>),
        c("step_evaluate_v192", evaluate::<ApiV>),
        c("step_finalize_p192t", |e| finalize(e, &P192T)),
        c("step_finalize_v192t", |e| finalize(e, &V192T)),
        c("step_finalize_b192", |e| finalize(e, &Suite { n_main: 3, slots: 24, ..B192 })),
        c("step_draw_p192t", |e| draw(e, &P192T)),
        c("step_draw_v192", |e| draw(e, &V192)),
        c("step_slot_v192", slot),
        c("step_commit_p192t", |e| committed(e, P192T)),
        c("step_commit_v192", |e| committed(e, V192)),
        c("step_client_p192t", |e| client_rounds(e, P192T)),
        c("step_client_v192t", |e| client_rounds(e, V192T)),
        c("step_key_p192t", |e| key_rounds(e, P192T)),
        c("step_ranges_p192t", |e| key_tests(e, P192T)),
        c("step_ranges_v192", |e| key_tests(e, V192)),
    ]
}
