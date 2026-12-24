//! The key proof: mutations, false links and witnesses, malformed keys and a forgery, each beside a proof that passes.
mod common;
use common::*;
use sylvanite_core::params::HW;
use sylvanite_core::nizk::*;
use sylvanite_core::nizk_b::coins_b;
use sylvanite_core::nizk_decs::*;
use sylvanite_core::nizk_pk::*;
use sylvanite_core::nizk_vec::*;
use sylvanite_core::ntt::roots;
use sylvanite_core::pack::packed_words;
use sylvanite_core::tags::N_CHAL;
use sylvanite_core::xof::{hash, Digest};

struct K { p: ParamsPk, pk: Pk, x: Vec<i64>, pf: Vec<u64> }
fn each(f: impl Fn(&str, &Env, &mut K, &mut Rng)) {
    for (i, (n, s)) in suites().into_iter().enumerate() {
        let (e, mut r) = (env(&small(s)), Rng::new(i as u64));
        let (p, mut pk) = (params_pk(&e.s, &e.z, &COS_T), Pk::random(&e, &mut r));
        let (x, pf, _) = keygen(&e, &p, &mut pk, &mut r);
        f(n, &e, &mut K { p, pk, x, pf }, &mut r);
    }
}
fn verify(e: &Env, k: &K, h0: &Digest, pf: &[u64]) -> bool { verify_pk(&e.z, &e.t, &k.p, &k.pk.stmt(e), h0, pf) }
/// A proof for the committed values f(w), where w is the witness for x under the parameters p.
fn cheat(e: &Env, p: &ParamsPk, pk: &Pk, h0: &Digest, x: &[i64], seed: u64, f: &dyn Fn(&mut Vec<u64>)) -> Vec<u64> {
    let (mut r, rt) = (Rng::new(seed), roots(&e.z, p.b.decs.logn as usize, p.b.decs.psi));
    (0..50).find_map(|_| {
        let y = guard_mask(e, p, x, &mut r);
        let mut w = pk_witness(&e.z, &e.t, p, &to_ntt(e, x), &y).expect("witness");
        f(&mut w);
        prove_b(&e.z, &e.t, &rt, p, &pk.stmt(e), h0, &w, &e.z.vfrom_i64(x), &y, &r.fs(&e.z, coins_b(&p.b)))
    }).unwrap()
}
fn offsets(e: &Env, p: &ParamsPk) -> [usize; 4] {
    let (d, b) = (&p.b.decs, e.z.bits);
    let oz = HW + packed_words(b, d.eta * d.d1);
    let oq = oz + packed_words(p.guard.zb, p.guard.rows);
    let on = oq + packed_words(b, p.b.rho * p.b.dq1);
    [oz, oq, on, on + 1 + packed_words(b, d.ell * d.nopen)]
}
fn wave(deg: usize, amp: f64) -> impl Iterator<Item = i64> { (0..deg).map(move |c| (amp * (std::f64::consts::PI * 11.0 * c as f64 / deg as f64).cos()).round() as i64) }

#[test]
fn mutations() {
    each(|name, e, k, r| {
        let (d, b, [oz, oq, on, os]) = (&k.p.b.decs, e.z.bits, offsets(e, &k.p));
        let secs = [("root", 0, HW, 64), ("C", HW, d.eta * d.d1, b), ("z", oz, k.p.guard.rows, k.p.guard.zb), ("Q", oq, k.p.b.rho * k.p.b.dq1, b),
            ("nonce", on, 1, 32), ("columns", on + 1, d.ell * d.nopen, b), ("siblings", os, k.pf.len() - os, 64)];
        let (st, h0) = (k.pk.stmt(e), k.pk.h0());
        mutate_all(&e.z, &k.pf, &secs, r, name == "P192T", &|w| verify_pk(&e.z, &e.t, &k.p, &st, &h0, w));
    });
}

#[test]
fn false_links() {
    each(|_, e, k, _| {
        let h0 = k.pk.h0();
        assert!(verify(e, k, &h0, &cheat(e, &k.p, &k.pk, &h0, &k.x, 1, &|_| ())));
        for c in 0..4 {
            fn at(pk: &mut Pk, c: usize) -> &mut u64 { match c { 0 => &mut pk.a[1][3], 1 => &mut pk.b[0][0], 2 => &mut pk.u.last_mut().unwrap()[9], _ => &mut pk.v.last_mut().unwrap()[255] } }
            let old = *at(&mut k.pk, c);
            *at(&mut k.pk, c) = e.z.add(old, 1);
            assert!(!verify(e, k, &h0, &k.pf), "case {c}");
            let h = k.pk.h0();
            assert!(!verify(e, k, &h, &cheat(e, &k.p, &k.pk, &h, &k.x, 2, &|_| ())), "case {c}");
            *at(&mut k.pk, c) = old;
        }
        // The last column carries another key.
        if e.s.m > 1 {
            let v = k.pk.v.last_mut().unwrap();
            *v = vadd(&e.z, v, &e.tinv);
            let h = k.pk.h0();
            assert!(!verify(e, k, &h, &cheat(e, &k.p, &k.pk, &h, &k.x, 3, &|_| ())));
        }
    });
}

#[test]
fn false_witness_values() {
    each(|_, e, k, _| {
        let (h0, p, z) = (k.pk.h0(), &k.p, &e.z);
        let rejects = |f: &dyn Fn(&mut Vec<u64>)| !verify(e, k, &h0, &cheat(e, p, &k.pk, &h0, &k.x, 4, f));
        assert!(!rejects(&|_| ()));
        // Digits (2, 0) in place of (0, 1): every linear constraint still holds.
        assert!(rejects(&|w| { let i = (p.bo..p.bo + p.groups[0].fb - 1).chain(p.bo + p.groups[0].fb..w.len()).find(|&i| w[i] == 0 && w[i + 1] == 1).unwrap(); (w[i], w[i + 1]) = (2, 0); }));
        let go = p.nel * p.deg;
        for i in [0, go - 1, go, go + 1, p.bo, p.bo + p.groups[0].fb] { assert!(rejects(&|w| w[i] = z.sub(1, w[i])), "value {i}"); }
        let last = p.b.m * p.b.k - 1;
        assert!(rejects(&|w| w[last] = 2));
        let yo = go + p.groups.iter().filter(|g| g.spectral).count() * p.deg / 2;
        assert!(rejects(&|w| w[yo] = z.add(w[yo], 1)));
    });
}

/// Keys just outside the certified set: one bound is lowered to one below the key's value. The cheater
/// keeps the bits for the old bound, or repairs the linear equation with a digit that is not a bit.
#[test]
fn malformed_keys() {
    each(|_, e, k, r| {
        let (z, deg, h, good, h0) = (&e.z, e.s.deg, e.s.deg / 2, k.x.clone(), k.pk.h0());
        let (real, xs, y) = (params_pk(&e.s, z, &COS_T), to_ntt(e, &good), guard_mask(e, &k.p, &good, r));
        let w = pk_witness(z, &e.t, &real, &xs, &y).unwrap();
        let mut bit0 = real.bo;
        for g in 0..3 {
            let gr = real.groups[g];
            for emb in [None, Some(0), Some(h - 1)] {
                if emb.is_some() && !gr.spectral { continue; }
                let (at, n) = match emb { None => (bit0, gr.fb), Some(i) => (bit0 + gr.fb + i * gr.nb, gr.nb) };
                let slack: u64 = (0..n).map(|u| w[at + u] << u).sum();
                let lower = |p: &mut ParamsPk, by: u64| match emb { None => p.groups[g].f2 = gr.f2 - by, Some(i) => p.bd[g][i] = real.bd[g][i] - by };
                lower(&mut k.p, slack);
                assert!(verify(e, k, &h0, &cheat(e, &k.p, &k.pk, &h0, &good, 7, &|_| ())));
                lower(&mut k.p, slack + 1);
                assert!(pk_witness(z, &e.t, &k.p, &xs, &y).is_none());
                let forge = |f: &dyn Fn(&mut Vec<u64>)| {
                    let (mut r, rt) = (Rng::new(8), roots(z, real.b.decs.logn as usize, real.b.decs.psi));
                    (0..50).find_map(|_| {
                        let y = guard_mask(e, &real, &good, &mut r);
                        let mut w = pk_witness(z, &e.t, &real, &xs, &y).unwrap();
                        f(&mut w);
                        prove_b(z, &e.t, &rt, &k.p, &k.pk.stmt(e), &h0, &w, &z.vfrom_i64(&good), &y, &r.fs(z, coins_b(&real.b)))
                    }).unwrap()
                };
                assert!(!verify(e, k, &h0, &forge(&|_| ())));
                assert!(!verify(e, k, &h0, &forge(&|w| w[at] = z.sub(w[at], slack + 1))));
                lower(&mut k.p, 0);
            }
            bit0 += gr.fb + if gr.spectral { gr.nb * h } else { 0 };
        }
        // One large embedding inside the norm bound.
        let mut x = good.clone();
        x[..4 * deg].fill(0);
        for (c, v) in wave(deg, 2.6).enumerate() { x[c] = v; }
        assert!(pk_witness(z, &e.t, &real, &to_ntt(e, &x), &y).is_none());
        // k~ outside R_d.
        if e.s.s > 1 {
            let mut x = good.clone();
            let n = x.len();
            x[n - 1] = 1;
            k.pk.link(e, &to_ntt(e, &x));
            let h0 = k.pk.h0();
            assert!(!verify(e, k, &h0, &cheat(e, &k.p, &k.pk, &h0, &x, 5, &|_| ())));
        }
        // The guard norm alone.
        k.pk.link(e, &to_ntt(e, &good));
        let (h0, t) = (k.pk.h0(), k.p.guard.zsq);
        k.p.guard.zsq = t * 3 / 2;
        let pf = cheat(e, &k.p, &k.pk, &h0, &good, 6, &|_| ());
        assert!(verify(e, k, &h0, &pf));
        k.p.guard.zsq = t;
        assert!(!verify(e, k, &h0, &pf));
    });
}

/// If h0 omits B, the prover moves B after seeing the challenges and proves a key
/// whose P_v has one huge embedding.
#[test]
fn b_must_be_hashed() {
    each(|_, e, k, _| {
        let (z, s, p) = (&e.z, &e.s, &k.p);
        let (deg, cols, xs) = (s.deg, s.tau * s.m, to_ntt(e, &k.x));
        let mut d: Vec<u64> = wave(deg, 40.0).map(|v| z.from_i64(v)).collect();
        e.t.fwd(z, &mut d);
        k.pk.v[0] = vadd(z, &k.pk.v[0], &d);
        let weak = hash(7, &[concat(&k.pk.a), concat(&k.pk.u), concat(&k.pk.v)].concat());
        let pf = cheat(e, p, &k.pk, &weak, &k.x, 9, &|_| ());
        assert!(!verify(e, k, &weak, &pf));
        let ([oz, oq, ..], dc) = (offsets(e, p), &p.b.decs);
        let h3 = absorb(dc, 1, &absorb(dc, 0, &absorb_root(dc, &weak, &pf), &pf[HW..oz]), &pf[oz..oq]);
        let ch = cut(&uniform_vec(z, dtag(dc, N_CHAL, 2), &h3, p.b.rho * p.nc).unwrap(), 0, p.b.rho, p.nc);
        let ov = p.guard.rows + s.tau * (deg - s.d) + s.n * cols * deg;
        let m: Vec<Vec<u64>> = ch.iter().map(|x| (0..p.b.rho).map(|c| (0..cols).fold(0, |a, j| z.add(a, z.mul(x[ov + j * deg + c], xs[j][c])))).collect()).collect();
        let mv = solve(z, &m, &ch.iter().map(|x| z.dot(&x[ov..ov + deg], &d)).collect::<Vec<_>>());
        for c in 0..p.b.rho { k.pk.b[0][c] = z.add(k.pk.b[0][c], mv[c]); }
        let forged = cheat(e, p, &k.pk, &weak, &k.x, 9, &|_| ());
        assert!(verify(e, k, &weak, &forged), "the forgery needs the weak h0 to pass");
        let h0 = k.pk.h0();
        assert!(!verify(e, k, &h0, &forged) && !verify(e, k, &h0, &cheat(e, p, &k.pk, &h0, &k.x, 9, &|_| ())));
    });
}
