//! The client proof: completeness, mutations, false statements, norms, grinding, domains and known exploits.
mod common;
use sylvanite_core::params::HW;
use common::*;
use sylvanite_core::nizk::*;
use sylvanite_core::nizk_a::*;
use sylvanite_core::nizk_decs::*;
use sylvanite_core::nizk_stmt::forward;
use sylvanite_core::nizk_vec::*;
use sylvanite_core::ntt::roots;
use sylvanite_core::pack::packed_words;

fn instance(e: &Env, r: &mut Rng) -> (Pk, Client, Vec<u64>) {
    let pk = Pk::random(e, r);
    loop {
        let c = client(e, &pk, r);
        if let Some(pf) = c.prove(e, &r.digest()) { return (pk, c, pf); }
    }
}
fn each(f: impl Fn(&str, &Env, &mut Rng)) { for (i, (n, s)) in suites().into_iter().enumerate() { f(n, &env(&small(s)), &mut Rng::new(i as u64)); } }
fn stmt(e: &Env, c: &Client) -> Stmt {
    let mut ct = [c.u.clone(), ring_mul(e, &e.th, &c.v)].concat();
    ct.resize(c.p.ne, 0);
    Stmt { x0: c.hh.iter().zip(&e.tinv).map(|(&a, &b)| e.z.mul(a, b)).collect(), x1: vscale(&e.z, &e.tinv, e.z.q - 1), ct }
}
fn derived(e: &Env, c: &Client) -> Vec<u64> { let st = stmt(e, c); vsub(&e.z, &st.ct, &forward(&e.z, &e.t, &c.p.shape, &c.key, &st.x0, &st.x1, &c.w)) }
/// A prover that claims the derived values ev, whatever the statement says.
fn cheat(e: &Env, c: &Client, ev: &[u64], r: &mut Rng) -> Vec<u64> {
    let rt = roots(&e.z, c.p.decs.logn as usize, c.p.decs.psi);
    (0..50).find_map(|_| prove_a(&e.z, &e.t, &rt, &c.p, &c.key, &stmt(e, c), &c.h0(), &c.w, ev, &c.y, &r.fs(&e.z, coins_a(&c.p)))).unwrap()
}

#[test]
fn full_size_completeness() {
    for (i, (_, s)) in suites().into_iter().enumerate() {
        let e = env(&s);
        let (_, c, pf) = instance(&e, &mut Rng::new(50 + i as u64));
        assert!(c.verify(&e, &pf));
    }
}

#[test]
fn mutations() {
    each(|name, e, r| {
        let (_, c, pf) = instance(e, r);
        let (p, l, b) = (&c.p, layout(&e.z, &c.p), e.z.bits);
        let mut secs = vec![("root", 0, HW, 64), ("C", HW, p.decs.eta * p.decs.d1, b), ("z0", l.z1, p.p1.rows, p.p1.zb), ("z1", l.z2, p.p2.rows, p.p2.zb)];
        for j in 0..p.mu as usize { secs.push(("sumcheck", l.s + j * packed_words(b, 2 * p.e), 2 * p.e, b)); }
        secs.extend([("V", l.v, p.e * p.decs.d1, b), ("nonce", l.nonce, 1, 32), ("columns", l.nonce + 1, p.decs.ell * p.decs.nopen, b), ("siblings", l.sibs, pf.len() - l.sibs, 64)]);
        mutate_all(&e.z, &pf, &secs, r, name == "P192T" || name == "V192", &|w| c.verify(e, w));
    });
}

/// Moves u inside the kernel of the batched form. Only h0 stops it.
#[test]
fn statement_must_be_hashed() {
    each(|_, e, r| {
        let (_, mut c, pf) = instance(e, r);
        let (z, p, h0) = (&e.z, &c.p, c.h0());
        let l = layout(z, p);
        let h2 = absorb(&p.decs, 0, &absorb_root(&p.decs, &h0, &pf), &pf[HW..l.z1]);
        let h3 = absorb(&p.decs, 1, &h2, &pf[l.z1..l.s]);
        let g = pull_back(z, p, &expand_r(&p.decs, &h2, 0, &p.p1), &expand_r(&p.decs, &h2, 1, &p.p2), &batching(z, p, &h3).unwrap());
        let big = z.q / 3;
        let m: Vec<Vec<u64>> = g.iter().map(|x| x[p.nw..p.nw + p.e].to_vec()).collect();
        let d = solve(z, &m, &g.iter().map(|x| z.neg(z.mul(big, x[p.nw + p.e]))).collect::<Vec<_>>());
        for i in 0..p.e { c.u[i] = z.add(c.u[i], d[i]); }
        c.u[p.e] = z.add(c.u[p.e], big);
        assert!(client_verify(z, &e.t, p, &c.key, &e.th, &e.tinv, &c.hh, &h0, &c.u, &c.v, &pf), "the exploit needs a stale h0 to pass");
        assert!(!c.verify(e, &pf));
    });
}

#[test]
fn false_statements() {
    each(|_, e, r| {
        let (pk, mut c, pf) = instance(e, r);
        let (z, ev, h0) = (&e.z, derived(e, &c), c.h0());
        let pf0 = cheat(e, &c, &ev, r);
        assert!(c.verify(e, &pf0));
        // Each public value changed, with the old proof under the old h0, and with a fresh proof for the old witness.
        let n = c.u.len();
        for k in 0..6 {
            if k == 4 && e.s.tau == 1 { continue; }
            fn at(c: &mut Client, k: usize, n: usize) -> &mut u64 {
                match k { 0 => &mut c.u[3], 1 => &mut c.u[n - 1], 2 => &mut c.v[0], 3 => c.v.last_mut().unwrap(), 4 => &mut c.hh[5], _ => &mut c.key[1][2][7] }
            }
            let old = *at(&mut c, k, n);
            *at(&mut c, k, n) = z.add(old, 1 << (z.bits - 2));
            assert!(!client_verify(z, &e.t, &c.p, &c.key, &e.th, &e.tinv, &c.hh, &h0, &c.u, &c.v, &pf), "case {k}");
            let p2 = cheat(e, &c, &ev, r);
            assert!(!c.verify(e, &p2), "case {k}");
            assert!(c.prove(e, &r.digest()).is_none(), "case {k}: the honest prover gives up");
            *at(&mut c, k, n) = old;
        }
        // A derived value that is off by one, in each block.
        for i in [0, ev.len() / 2, ev.len() - 1] {
            let mut e2 = ev.clone();
            e2[i] = z.add(e2[i], 1);
            assert!(!c.verify(e, &cheat(e, &c, &e2, r)));
        }
        // Another key id, and a proof for another instance.
        let (_, c2, pf2) = { let c2 = client(e, &pk, r); let p = cheat(e, &c2, &derived(e, &c2), r); ((), c2, p) };
        assert!(c2.verify(e, &pf2) && !c.verify(e, &pf2) && !c2.verify(e, &pf));
        c.kid[0] ^= 1;
        assert!(!c.verify(e, &pf));
    });
}

/// A client that picks beta_1 freely, so that e' is long, and claims a short e'.
#[test]
fn tag_is_enforced() {
    each(|_, e, r| {
        if e.s.tau == 1 { return; }
        let (_, mut c, _) = instance(e, r);
        let (z, ev) = (&e.z, derived(e, &c));
        let (i, lr, lm) = (c.w.len() - 1, c.u.len(), c.v.len());
        c.w[i] = z.add(c.w[i], 1);
        let d = vsub(z, &ev, &derived(e, &c));
        c.u = vadd(z, &c.u, &d[..lr]);
        c.v = vadd(z, &c.v, &ring_mul(e, &e.tinv, &d[lr..lr + lm]));
        assert_eq!(derived(e, &c)[..lr + lm], ev[..lr + lm]);
        assert!(c.prove(e, &r.digest()).is_none());
        assert!(!c.verify(e, &cheat(e, &c, &ev, r)));
    });
}

/// Proofs that are consistent except for the norm of one z.
#[test]
fn norms_are_checked() {
    each(|_, e, r| {
        for a in 0..2 {
            let (_, mut c, _) = instance(e, r);
            let (t1, t2, j) = (c.p.p1.zsq, c.p.p2.zsq, c.p.p1.rows);
            let y = if a == 0 { &mut c.y[..j] } else { &mut c.y[j..] };
            for v in y.iter_mut() { *v = e.z.from_i64(e.z.centre(*v) * 5 / 4); }
            assert!(c.prove(e, &r.digest()).is_none());
            if a == 0 { c.p.p1.zsq *= 4 } else { c.p.p2.zsq *= 4 }
            let pf = cheat(e, &c, &derived(e, &c), r);
            assert!(c.verify(e, &pf));
            (c.p.p1.zsq, c.p.p2.zsq) = (t1, t2);
            assert!(!c.verify(e, &pf));
        }
        let (_, c, _) = instance(e, r);
        let go = |b1, b2| client_prove(&e.z, &e.t, &c.p, &c.key, &e.th, &e.tinv, &c.hh, &c.h0(), &c.u, &c.v, &c.w, &c.y, b1, b2, &[1; HW]);
        assert!(go(1, u128::MAX >> 1).is_none() && go(u128::MAX >> 1, 1).is_none());
    });
}

#[test]
fn grinding_and_domains_are_checked() {
    each(|_, e, r| {
        let (_, mut c, _) = instance(e, r);
        let ev = derived(e, &c);
        c.p.decs.grind = 0;
        let pfs: Vec<_> = (0..4).map(|_| cheat(e, &c, &ev, r)).collect();
        assert!(pfs.iter().all(|p| c.verify(e, p)));
        c.p.decs.grind = 20;
        assert!(pfs.iter().all(|p| !c.verify(e, p)));
        c.p.decs.grind = 0;
        c.p.decs.suite ^= 8;
        assert!(!c.verify(e, &pfs[0]));
        c.p.decs.suite ^= 8;
        c.p.decs.sys ^= 0xc0;
        assert!(!c.verify(e, &pfs[0]));
    });
}
