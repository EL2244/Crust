//! The many-message key: honest rows pass, and each planted fault is refused by the check that it aims at.
use shifted_keys::{many::*, model::rng, ring::*, signer::Refusal, words::*};
fn setup(i: usize) -> (Params, Secret, Export, Shift, Request) {
    let p = Params::new(Chain { net: 1, id: [0x11; 32] });
    let mut x = rng("many", i);
    let k = Secret::new(&p, &[i as u8; 32]);
    let e = k.export(&p);
    let ob = x.take();
    let (theta, s, _) = draw(&p, &e, &ob, 1, &mut x);
    let q = Request { theta, ob, n: 1, kd: s.kd, m: x.take() };
    (p, k, e, s, q)
}
fn row(s: &Shift, g: &[u8]) -> Vec<u8> {
    [&key_bytes(&s.t1)[..], &g[..SIG]].concat()
}
#[test]
fn many_messages_under_one_key() {
    let (p, _, e, s, mut q) = setup(0);
    assert!(
        Link::new(&e, &s).holds(&p)
            && parse_key(&key_bytes(&s.t1)) == s.t1
            && Export::parse(&e.bytes()) == Some(e.clone())
            && Request::parse(&q.bytes()) == Some(q.clone())
    );
    for i in 0..20 {
        q.m[0] = i;
        let g = answer(&p, &[0; 32], &[1; 32], &[i; 32], &q, Quirk::default(), true).unwrap().0;
        let r = row(&s, &g);
        assert_eq!((g.len(), r.len(), e.bytes().len()), (5368, 7992, 4480));
        let w = verify(&p, &r, &q.m, 1).unwrap();
        let rk: V6 = zip(&w.t1, &p.b0, |t, b| md(512 * t - b));
        assert_eq!(zip(&p.f(&w.z1, &w.rho), &sc(&ntt(&w.z0), &nttv(&rk)), |a, b| md(a - b)), map(&w.w1, |v| GAM * v));
        assert!(verify(&p, &r, &q.m, 0).is_none() && verify(&p, &r, &q.ob, 1).is_none())
    }
    q.theta[0] ^= 1;
    assert_eq!(answer(&p, &[0; 32], &[1; 32], &[0; 32], &q, Quirk::default(), false), Err(Refusal::Key));
}
#[test]
fn flipped_bits_are_refused() {
    let (p, _, _, s, q) = setup(0);
    let r = row(&s, &answer(&p, &[0; 32], &[1; 32], &[2; 32], &q, Quirk::default(), false).unwrap().0);
    for i in (0..8 * ROW).filter(|i| i % 11 == 0 || *i >= 8 * (ROW - 40)) {
        let mut r = r.clone();
        r[i / 8] ^= 1 << (i % 8);
        assert!(verify(&p, &r, &q.m, 1).is_none(), "{i}")
    }
}
#[test]
fn each_check_is_needed() {
    let (p, k, _, s, q) = setup(1);
    let mu = p.mu(&s.kd, &q.m, 1);
    let only = |c, r: &[u8], m: &Word| verify(&p, r, m, 1).is_none() && verify_without(&p, r, m, 1, Some(c)).is_some();
    let r = row(&s, &sign(&p, &k, &s, &ZERO, &mu, &ZERO, false, Quirk::default()).unwrap().0);
    assert!(only(Check::Parity, &r, &ZERO));
    let mut g = r.clone();
    g[ROW - 1] = 1;
    assert!(r[ROW - 1] == 0 && only(Check::Canonical, &g, &q.m));
    for c in [Check::Norm, Check::Spectral] {
        assert!(
            (0..200).any(|i| only(c, &row(&s, &sign(&p, &k, &s, &ZERO, &mu, &[i; 32], false, Quirk { step: None, no_final: true }).unwrap().0), &q.m)),
            "{c:?}"
        )
    }
    // 512 t1 = q - 1 is out of range, but is the key 0 with the remainder moved by one
    let (p, k, s) = (2..)
        .map(setup)
        .find_map(|(p, k, _, mut s, _)| {
            let i = s.t1.as_flattened().iter().position(|&t| t == 0)?;
            s.t1.as_flattened_mut()[i] = 16368;
            s.e.as_flattened_mut()[i] += 1;
            s.kd = p.kd(1, &s.t1);
            Some((p, k, s))
        })
        .unwrap();
    let r = row(&s, &sign(&p, &k, &s, &ZERO, &p.mu(&s.kd, &q.m, 1), &ZERO, false, Quirk::default()).unwrap().0);
    assert!(verify(&p, &r, &q.m, 1).is_none() && verify_without(&p, &r, &q.m, 1, Some(Check::T1)).is_some());
}
#[test]
fn shifts_round_modulo_q() {
    // a coefficient of t + A r in [q - 256, q) rounds to t1 = 0; about one shift in 22 has one
    let i = (0..250).find(|&i| matches!(setup(i), (p, _, e, s, _) if !within(&p.f(&s.r, &e.t), 0, Q - 257))).unwrap();
    let (p, _, e, s, q) = setup(i);
    let j = p.f(&s.r, &e.t).as_flattened().iter().position(|&v| v >= Q - 256).unwrap();
    assert!(s.t1.as_flattened()[j] == 0 && s.e.as_flattened()[j] < 0 && Link::new(&e, &s).holds(&p));
    let g = answer(&p, &[i as u8; 32], &[1; 32], &[0; 32], &q, Quirk::default(), false).unwrap().0;
    assert!(verify(&p, &row(&s, &g), &q.m, 1).is_some());
}
#[test]
fn links_refuse_false_witnesses() {
    let (p, _, e, s, _) = setup(0);
    let l = Link::new(&e, &s);
    let mut b = l.clone();
    b.h[0][0] ^= 1;
    assert!(b.ranges() && b.capped() && !b.equation(&p));
    let mut b = l.clone();
    b.e[0][0] += 1024;
    b.t1[0][0] -= 2;
    assert!(!b.ranges() && b.capped() && b.equation(&p));
    let mut b = l.clone();
    for (e, h) in b.e.as_flattened_mut().iter_mut().zip(b.h.as_flattened_mut()) {
        let d = if *e < 0 { -1 } else { 1 } * (287 - e.abs()) / 64;
        if *h + d >= 0 {
            *e += 64 * d;
            *h += d
        }
    }
    assert!(b.ranges() && !b.capped() && b.equation(&p));
}
