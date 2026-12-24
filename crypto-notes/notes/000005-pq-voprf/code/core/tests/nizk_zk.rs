//! A rank test of zero knowledge. The proof modules are compiled again over a transcript that ignores the
//! messages, so all challenges are fixed and the view is an affine function of the blinding values.
#![allow(dead_code)]
extern crate alloc;
mod common;
use sylvanite_core::params::HW;
use common::{env, Env, Pk, Rng, Span, COS_T, P192T, V192T};
use sylvanite_core::{ext, halves, keccak, merkle, ntt, pack, par, params, rs, suites, tags, wire, xof, zq};
mod transcript {
    pub use sylvanite_core::transcript::{grind, queries, uniform_fill};
    use sylvanite_core::xof::{hash, Digest};
    pub fn fs(tag: u64, h: &Digest, _: &[u64]) -> Digest { hash(tag, h) }
}
#[path = "../src/nizk.rs"] mod nizk;
#[path = "../src/nizk_a.rs"] mod nizk_a;
#[path = "../src/nizk_b.rs"] mod nizk_b;
#[path = "../src/nizk_decs.rs"] mod nizk_decs;
#[path = "../src/nizk_pk.rs"] mod nizk_pk;
#[path = "../src/nizk_proj.rs"] mod nizk_proj;
#[path = "../src/nizk_stmt.rs"] mod nizk_stmt;
#[path = "../src/nizk_vec.rs"] mod nizk_vec;
use nizk_vec::*;
use pack::{packed_words, unpack};
use params::*;

fn toy(mut s: Suite) -> Env {
    (s.deg, s.d, s.s, s.n, s.m, s.j1, s.j2) = (32, 16, 2, 1, 1, 8, 8);
    s.t = [0; MAX_D];
    (s.t[0], s.t[1]) = (5, 1);
    (s.zb1, s.zb2, s.t1_sq, s.t2_sq) = (s.qb - 1, s.qb - 1, u128::MAX >> 1, u128::MAX >> 1);
    s.client = ClientNizk { log_d: 7, k: 12, rows: 10, mu: 5, ell: 3, eta: 2, grind: 0 };
    let g = |first, count, spectral| Group { first, count, f2: 4000, fb: 12, spectral, nb: if spectral { 22 } else { 0 }, bd: [4_000_000; MAX_D / 2] };
    s.pk = PkNizk { log_d: 7, k: 16, rows: 18 + (36 + 16 * 22usize).div_ceil(16), ell: 3, eta: 2, grind: 0, jg: 8, tg2: u128::MAX >> 1, zbg: s.qb - 1, groups: [g(0, 4, true), g(4, 2, false), g(6, 2, false)], ..s.pk };
    env(&s)
}
fn unit(n: usize, i: usize) -> Vec<u64> { let mut v = vec![0; n]; v[i] = 1; v }

#[test]
fn client_view_has_full_rank_and_hides_the_witness() {
    for s in [P192T, V192T] {
        let (e, mut r) = (toy(s), Rng::new(3));
        let (z, p) = (&e.z, nizk::params_a(&e.s, &e.z));
        let pk = Pk::random(&e, &mut r);
        let key = nizk::key_matrix(z, &p.shape, &nizk_pk::PkStmt { a: pk.a, b: pk.b, u: pk.u, v: pk.v, tinv: e.tinv.clone() }, &e.th);
        let (w, ev, y) = (r.gs(z, p.nw, 9.0), r.gs(z, p.ne, 9.0), r.gs(z, 16, 99.0));
        let (x0, x1) = (r.fs(z, 32), r.fs(z, 32));
        let ct = vadd(z, &ev, &nizk_stmt::forward(z, &e.t, &p.shape, &key, &x0, &x1, &w));
        let st = nizk_a::Stmt { x0, x1, ct };
        let (rt, l, nc) = (ntt::roots(z, 7, p.decs.psi), nizk_a::layout(z, &p), nizk_a::coins_a(&p));
        let (mu, d1) = (p.mu as usize, p.decs.d1);
        // The view, with the sumcheck messages and the low part of V first; and the z words.
        let run = |w: &[u64], ev: &[u64], y: &[u64], c: &[u64]| {
            let pf = nizk_a::prove_a(z, &e.t, &rt, &p, &key, &st, &[1; HW], w, ev, y, c).unwrap();
            let rd = |o, n| unpack(z.bits, n, z.q, &pf, o).unwrap();
            let mut v: Vec<u64> = (0..mu).flat_map(|j| rd(l.s + j * packed_words(z.bits, 2 * p.e), 2 * p.e)).collect();
            let vp = cut(&rd(l.v, p.e * d1), 0, p.e, d1);
            v.extend(concat(&window(&vp, 0, p.k)));
            v.extend(concat(&window(&vp, p.k, d1)));
            v.extend(rd(HW, p.decs.eta * d1));
            v.extend(rd(l.nonce + 1, p.decs.ell * p.decs.nopen));
            (v, pf[l.z1..l.s].to_vec(), nizk_a::verify_a(z, &e.t, &p, &key, &st, &[1; HW], &pf))
        };
        let (base, zw, ok) = run(&w, &ev, &y, &vec![0; nc]);
        assert!(ok);
        let low = (2 * mu + p.k) * p.e;
        let (mut all, mut part, mut ra, mut rp) = (Span::new(base.len()), Span::new(low), 0, 0);
        for i in 0..nc {
            let d = vsub(z, &run(&w, &ev, &y, &unit(nc, i)).0, &base);
            rp += part.insert(z, d[..low].to_vec()) as usize;
            ra += all.insert(z, d) as usize;
        }
        // The view is uniform up to one equation over K among the sumcheck messages and the low part of V.
        assert_eq!((ra, rp), (base.len() - p.e, p.e * (p.k + 2 * mu - 1)));
        // The simulator's witness: w = 0, y = z - R s(0).
        let h2 = nizk_decs::absorb(&p.decs, 0, &nizk_decs::absorb_root(&p.decs, &[1; HW], &[0; HW]), &[]);
        let rs = |s: &[u64]| [(&p.p1, 0), (&p.p2, 1)].iter().flat_map(|&(a, i)| nizk_proj::project(z, a, &nizk_decs::expand_r(&p.decs, &h2, i, a), &nizk_proj::gather(z, &a.segs, s))).collect::<Vec<_>>();
        let w0 = vec![0; p.nw];
        let y0 = vsub(z, &vadd(z, &y, &rs(&[&w[..], &ev].concat())), &rs(&[&w0[..], &st.ct].concat()));
        let (sim, zs, ok) = run(&w0, &st.ct, &y0, &vec![0; nc]);
        assert!(ok && zs == zw && sim != base);
        assert!(!all.insert(z, vsub(z, &sim, &base)), "the view depends on the witness");
        // Control: a false witness with the same z leaves the span.
        let (bad, zb, ok) = run(&w0, &[&[z.add(st.ct[0], 1)], &st.ct[1..]].concat(), &vsub(z, &y0, &rs(&unit(p.nw + p.ne, p.nw))), &vec![0; nc]);
        assert!(!ok && zb == zw && all.insert(z, vsub(z, &bad, &base)));
    }
}

#[test]
fn key_view_has_full_rank() {
    for s in [P192T, V192T] {
        let (e, mut r) = (toy(s), Rng::new(4));
        let (z, p) = (&e.z, nizk::params_pk(&e.s, &e.z, &COS_T));
        let mut pk = Pk::random(&e, &mut r);
        let x = common::key_secret(&e, &mut r, 2.0);
        let xs = common::to_ntt(&e, &x);
        pk.link(&e, &xs);
        let st = nizk_pk::PkStmt { a: pk.a, b: pk.b, u: pk.u, v: pk.v, tinv: e.tinv.clone() };
        let (d, y, rt, nc) = (&p.b.decs, r.gs(z, 8, 99.0), ntt::roots(z, 7, p.b.decs.psi), nizk_b::coins_b(&p.b));
        let oq = HW + packed_words(z.bits, d.eta * d.d1) + packed_words(p.guard.zb, 8);
        let on = oq + packed_words(z.bits, p.b.rho * p.b.dq1);
        // (opened W values; C, Q and opened B values)
        let run = |c: &[u64]| {
            let pf = nizk_pk::prove_pk(z, &e.t, &rt, &p, &st, &[1; HW], &xs, &y, c).unwrap();
            assert!(nizk_pk::verify_pk(z, &e.t, &p, &st, &[1; HW], &pf));
            let rd = |o, n| unpack(z.bits, n, z.q, &pf, o).unwrap();
            let cols = cut(&rd(on + 1, d.ell * d.nopen), 0, d.ell, d.nopen);
            (concat(&window(&cols, 0, p.b.m)), [rd(HW, d.eta * d.d1), rd(oq, p.b.rho * p.b.dq1), concat(&window(&cols, p.b.m, d.nopen))].concat())
        };
        let c0 = r.fs(z, nc);
        let (bw, bm) = run(&c0);
        let (mut sw, mut sm, mut rw, mut rm, nb) = (Span::new(bw.len()), Span::new(bm.len()), 0, 0, p.b.m * (d.ell + 1));
        for i in 0..nc {
            let (w, m) = run(&vadd(z, &c0, &unit(nc, i)));
            if i < nb { rw += sw.insert(z, vsub(z, &w, &bw)) as usize } else { assert_eq!(w, bw); rm += sm.insert(z, vsub(z, &m, &bm)) as usize }
        }
        // The opened W values are uniform; given them, the rest is uniform up to the rho sums.
        assert_eq!((rw, rm), (bw.len(), bm.len() - p.b.rho));
    }
}
