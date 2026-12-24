use rowcarry::{field::*, hash::*, pcs::*, poly::*};
fn fieldt<F: Fld>() {
    let mut r = Rng::new(1);
    for _ in 0..50 {
        let (a, b, c): (F, F, F) = (r.f(), r.f(), r.f());
        assert_eq!((a * b) * c, a * (b * c));
        assert_eq!(a * (b + c), a * b + a * c);
        if a != F::ZERO {
            assert_eq!(a * a.inv(), F::ONE);
        }
        assert_eq!(a.sqrt() * a.sqrt(), a);
        let k = F::omega(r.below(1 << 14) as u64);
        assert_eq!(a.mulk(k), a * F::k(k));
        assert_eq!(F::dot(&[a, b], &[b, c]), a * b + b * c);
        let w = if a.tr() { a + F::tr_one() } else { a };
        let u = w.as_root();
        assert_eq!(u * u + u, w);
    }
    for n in [0, 1, 2, 3, 7, 8, 30, 63] {
        let s: Vec<F> = r.fs(n);
        let f = from_roots(&s, 64);
        let x: F = r.f();
        let fx = s.iter().fold(F::ONE, |p, t| p * (x + *t));
        assert_eq!(eval(&f, x), fx);
        let e = encode(&[&f[..], &f[..]], 2);
        assert_eq!(e[2 * 201 + 1], eval(&f, F::dom(201)));
        let (a, sc): (F, F) = (r.f(), r.f());
        for c in [F::ZERO, F::tr_one()] {
            let mut g = vec![];
            while g.len() < n {
                let t: F = r.f();
                if !(a * t + c).tr() {
                    g.push(t)
                } else if g.len() + 2 <= n && r.below(4) == 0 {
                    g.push(t);
                    g.push(t)
                }
            }
            let h = norm_hint(&g, sc, a, c, 64).unwrap();
            let (p, q) = (eval(&h[..32], x), eval(&h[32..], x));
            assert_eq!(p * p + p * q + (a * x + c) * q * q, sc * eval(&from_roots(&g, 64), x));
        }
    }
    let mut p: Vec<(u64, F)> = (0..20).map(|_| (r.below(256) as u64, r.f())).collect();
    let (mut o, mut e) = (vec![F::ZERO; 32], vec![F::ZERO; 32]);
    for (x, c) in &p {
        for (a, b) in e.iter_mut().zip(tensor(&dpt(*x, 5), *c)) {
            *a += b;
        }
    }
    dom_weights(&mut p, &mut o);
    assert_eq!(o, e);
    let xs: Vec<F> = (0..7).map(|i| F::dom(3 * i + 9)).collect();
    let ys: Vec<F> = r.fs(7);
    let l = lagrange(&xs, &ys, 8);
    assert!(deg(&l) < Some(7) && eval(&l, xs[4]) == ys[4]);
}
#[test]
fn fields() {
    fieldt::<F256>();
    fieldt::<F16>();
    fieldt::<C<F256>>();
}
#[test]
fn hash_is_blake3() {
    let mut r = Rng::new(2);
    let (k, a, b) = (r.w(), r.w(), r.w());
    let t = tweak(7, 99, 12345);
    let m: [u8; 64] = unsafe { std::mem::transmute([a, b]) };
    let mut o = blake3::Hasher::new_keyed(unsafe { &std::mem::transmute(k) }).update(&m).finalize_xof();
    o.set_position(64 * t);
    let mut y = [0u8; 32];
    o.fill(&mut y);
    assert_eq!(h3(t, &k, &a, &b), unsafe { std::mem::transmute::<_, Dg>(y) });
    for w in [1, 2, 5] {
        let d: Vec<Dg> = (0..2048 * w).map(|_| r.w()).collect();
        assert_eq!(leaves(2, 3, &d, w)[1500], leaf(2, 3, 1500, &d[1500 * w..1501 * w]));
    }
}
#[test]
fn tail() {
    let mut r = Rng::new(3);
    let cd = Code { lk: 8, b: 2, t: 20 };
    let c = Com::<F256>::new((0..5).map(|_| r.fs(256)).collect(), cd);
    let mut p = some(&r.fs(11));
    p[9] = None;
    let mut f = c.m.concat();
    f.resize(2048, F256::ZERO);
    let k: F256 = r.f();
    let v = F256::dot(&f, &tensor(&p, k));
    for tl in [Tail { lv: vec![], g: 0 }, Tail { lv: vec![(2, 3, 12), (3, 4, 9)], g: 5 }] {
        let mut t = Tr::new(c.tree.root, vec![]);
        tail_prove(&mut t, &c, cd, &[(k, p.clone())], &tl);
        let go = |pf: Vec<Dg>, v| {
            let mut u = Tr::new(c.tree.root, pf);
            tail_verify(&mut u, c.tree.root, 5, cd, &[(k, p.clone())], v, &tl).and(u.done())
        };
        assert_eq!(go(t.pf.clone(), v), Ok(()));
        assert!(go(t.pf.clone(), v + k).is_err());
        for i in (0..t.pf.len()).step_by(7) {
            let mut q = t.pf.clone();
            q[i][1] ^= 4;
            assert!(go(q, v).is_err());
        }
    }
}
