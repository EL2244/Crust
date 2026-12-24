use rayon::prelude::*;
use rowcarry::{field::*, hash::*, link::*, pcs::*, poly::*};
use {Chk::*, Fmt::*, Kind::*, Mode::*};
type F = F256;
fn lp(ln: usize, mode: Mode, fmt: Fmt, t: usize, q: usize, h: usize, u: usize, kind: Kind, chk: Chk) -> Lp {
    Lp { ln, mode, fmt, t, q, h, u, kind, chk, g: 0 }
}
fn cd(g: usize) -> Code {
    Code { lk: lg(g), b: 2, t: 30 }
}
fn add<F: Fld>(a: &[F], b: &[F]) -> Vec<F> {
    let mut o = a.to_vec();
    o.resize(a.len().max(b.len()), F::ZERO);
    for (x, y) in o.iter_mut().zip(b) {
        *x += *y;
    }
    o
}
fn bare<F: Fld>(u: U<F>) -> Obj<F> {
    Obj { u, sigma: Z, y: vec![] }
}
/// One step, closed by the tail (or with the deferred claim dropped).
fn step<F: Fld>(p: &Lp, w: &Weak, role: Role, os: &[&Obj<F>], g: &[F], close: bool) -> Res<Dg> {
    let c = cd(g.len());
    let com = Com::new(vec![g.to_vec()], c);
    let tl = Tail { lv: vec![], g: 0 };
    let ds: Vec<Dg> = if role == Role::Load { os.iter().map(|o| o.d(p)).collect() } else { vec![] };
    let mut t = prove(p, w, role, os, &com.tree.root, g, &mut |_| None);
    let (a, d, mut v) = verify::<F>(p, w, role, &ds, c.lk, t.pf.clone())?;
    if close {
        close_prove(&a, &mut t, &com, c, &tl);
        v.pf = t.pf;
        close_verify(&a, &mut v, c, &tl)?;
    }
    Ok(d)
}
/// A load judged by the relation itself (fast; the host word is exact).
fn load<F: Fld>(p: &Lp, w: &Weak, os: &[&Obj<F>], g: &[F], salt: Dg) -> bool {
    let ds: Vec<Dg> = os.iter().map(|o| o.d(p)).collect();
    verify::<F>(p, w, Role::Load, &ds, lg(g.len()), prove(p, w, Role::Load, os, &salt, g, &mut |_| None).pf)
        .map_or(false, |a| mle(g, &a.0.rho) == a.0.v)
}
fn sigma<F: Fld>(w: &Weak, f: &[F]) -> Dg {
    start(w, &[], &Com::new(vec![f.to_vec()], cd(f.len())).tree.root, f).0.chal()
}
fn rate(n: u64, f: impl Fn(&mut Rng) -> bool + Sync) -> f64 {
    (0..n).into_par_iter().filter(|&i| f(&mut Rng::new(i))).count() as f64 / n as f64
}
/// Prints a measured rate, the rate that the attack predicts, and the bound for the full protocol.
/// A case that removes a rule (a `Weak` flag, or no pins) is meant to exceed that bound.
fn near(name: &str, m: f64, pred: f64, bound: f64, n: u64) {
    println!("link rate, {name}: measured {m:.5}, expected {pred:.5}, bound with every check {bound:.5}");
    assert!((m - pred).abs() <= 5. * (pred / n as f64).sqrt() + 1e-9, "{name}");
}
fn van<F: Fld>(x: impl Iterator<Item = u64>, k: usize) -> Vec<F> {
    from_roots(&x.map(F::dom).collect::<Vec<F>>(), k)
}
const OK: Weak = Weak {
    no_abs: false,
    no_pin: false,
    no_deg: false,
    n_free: false,
    extra_q: 0,
    biased: false,
    any_chk: false,
    z_no_root: false,
    free_store: false,
    any_prod: false,
};

fn complete<F: Fld>() {
    let mut r = Rng::new(6);
    let mut n = 0;
    for mode in [Bin, Tern] {
        for fmt in [Inter(0), Inter(1), Inter(3), Pts(1), Pts(2), Pts(3), Pts(5)] {
            for kind in [Exact, Stored, Canon] {
                for chk in [Whole, One] {
                    for (q, lk, g) in [(1, 6, 0), (2, 8, 3), (3, 7, 0)] {
                        let mut p = lp(6, mode, fmt, 7, q, 4, if kind == Exact { 0 } else { 5 }, kind, chk);
                        p.g = g;
                        let f: Vec<F> = r.fs(64);
                        let row = add(&f, &vec![F::ZERO; 1 << lk]);
                        let o = Obj::pinned(
                            &p,
                            &OK,
                            U::exact(&p, &OK, &f),
                            if kind == Stored { sigma(&OK, &row) } else { Z },
                            &f,
                        );
                        let legal = chk == Whole || kind == Exact && matches!(fmt, Pts(_));
                        assert_eq!(step(&p, &OK, Role::Load, &[&o], &row, true).is_ok(), legal, "{p:?}");
                        if !legal {
                            continue;
                        }
                        n += 1;
                        if kind == Stored {
                            assert_eq!(step(&p, &OK, Role::Store, &[&o], &row, true), Ok(o.d(&p)));
                        }
                        assert!(step(&p, &OK, Role::Load, &[&o], &add(&row, &r.fs(64)), true).is_err());
                        let pf = prove(&p, &OK, Role::Load, &[&o], &Z, &row, &mut |_| None).pf;
                        if F::BITS > 16 {
                            for i in (n % 5..pf.len()).step_by(5) {
                                let mut x = pf.clone();
                                x[i][3] ^= 1;
                                assert!(
                                    verify::<F>(&p, &OK, Role::Load, &[o.d(&p)], lk, x)
                                        .map_or(true, |a| mle(&row, &a.0.rho) != a.0.v),
                                    "{p:?} {i}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    let p = lp(5, Bin, Pts(2), 8, 2, 3, 0, Exact, One);
    let s: Vec<F> = r.fs(62);
    let o = |s: &[F]| bare(U::exact(&p, &OK, &from_roots(s, 32)));
    assert!(step(&p, &OK, Role::Load, &[&o(&s[..31]), &o(&s[31..])], &from_roots(&s, 64), true).is_ok());
    println!("link complete: {n} shapes, {}-bit field", F::BITS);
}
#[test]
fn completeness() {
    complete::<F>();
    complete::<F16>();
}

#[test]
fn probability_one_breaks() {
    for i in 0..20 {
        let mut r = Rng::new(i);
        let (f, g): (Vec<F>, Vec<F>) = (r.fs(64), r.fs(64));
        let both = |w: Weak, a: &dyn Fn(&Weak) -> bool| {
            assert!(a(&w));
            assert!(!a(&OK));
        };
        // an honest root chosen after the positions
        let p = lp(6, Bin, Pts(2), 16, 1, 5, 0, Exact, Whole);
        both(Weak { no_abs: true, ..OK }, &|w| {
            let mut xs = vec![];
            prove(
                &p,
                w,
                Role::Load,
                &[&bare(U::exact(&p, w, &f))],
                &Com::new(vec![g.clone()], cd(64)).tree.root,
                &g,
                &mut |x| {
                    xs = x.to_vec();
                    None
                },
            );
            let f = add(&g, &van(xs.iter().flat_map(|x| [p.pt(x.0, 0), p.pt(x.0, 1)]), 64));
            step(&p, w, Role::Load, &[&bare(U::exact(&p, w, &f))], &g, true).is_ok()
        });
        // domain scaled to a small set, row of full length
        for fmt in [Pts(2), Inter(1)] {
            let p = lp(2, Bin, fmt, 4, 1, 2, 0, Exact, Whole);
            both(Weak { no_deg: true, ..OK }, &|w| {
                step(&p, w, Role::Load, &[&bare(U::exact(&p, w, &f[..4]))], &add(&f[..4], &van(0..32, 64)), true)
                    .is_ok()
            });
        }
        let p = lp(6, Tern, Inter(2), 16, 2, 2, 6, Stored, Whole);
        let chainup = |p: &Lp, w: &Weak, o: &Obj<F>, f: &[F], g: &[F], close: bool| {
            f != g
                && step(p, w, Role::Store, &[o], f, close) == Ok(o.d(p))
                && step(p, w, Role::Load, &[o], g, true).is_ok()
        };
        // pin points independent of the root
        both(Weak { z_no_root: true, ..OK }, &|w| {
            let s = sigma(w, &f);
            let g = add(&f, &from_roots(&pin_points(&p, w, &Z, &s), 64));
            chainup(&p, w, &Obj::pinned(&p, w, U::exact(&p, w, &g), s, &f), &f, &g, true)
        });
        // the digest used before the storing step's claim is consumed
        let o = Obj::pinned(&p, &OK, U::exact(&p, &OK, &g), sigma(&OK, &f), &g);
        assert!(chainup(&p, &OK, &o, &f, &g, false));
        assert!(!chainup(&p, &OK, &o, &f, &g, true));
        // one fixed symbol per leaf
        let o = Obj::pinned(&p, &OK, U::exact(&p, &OK, &f), sigma(&OK, &f), &f);
        let mut e = vec![F::ZERO; 48];
        e.extend(from_roots::<F>(&pin_points(&p, &OK, &o.u.root, &o.sigma), 16));
        let gf = add(&f, &e);
        assert!(chainup(&Lp { chk: First, ..p }, &Weak { any_chk: true, ..OK }, &o, &f, &gf, true));
        assert!(!chainup(&p, &OK, &o, &f, &gf, true));
        assert!(!chainup(&Lp { chk: First, ..p }, &OK, &o, &f, &gf, true));
        // canonical pins with a path-free producer, coefficient vectors, any u < n; checked producer links
        let p = Lp { kind: Canon, u: 40, ..p };
        let o = Obj::pinned(&p, &OK, U::exact(&p, &OK, &g), Z, &g);
        let fc = add(&g, &from_roots(&pin_points(&p, &OK, &o.u.root, &Z), 64));
        both(Weak { free_store: true, ..OK }, &|w| chainup(&p, w, &o, &fc, &g, true));
        assert!(step(&p, &OK, Role::Load, &[&o], &fc, true).is_err());
        // sets, one pin
        let p = Lp { u: 1, ..p };
        let g = from_roots(&r.fs::<F>(63), 64);
        let o = Obj::pinned(&p, &OK, U::exact(&p, &OK, &g), Z, &g);
        let z = pin_points::<F>(&p, &OK, &o.u.root, &Z)[0];
        let mut s: Vec<F> = r.fs(62);
        s.push(z + o.y[0] * eval(&from_roots(&s, 64), z).inv());
        both(Weak { free_store: true, ..OK }, &|w| chainup(&p, w, &o, &from_roots(&s, 64), &g, true));
    }
}

#[test]
fn rates() {
    let n = 40000;
    let ex = |p: Lp, w: Weak, e: Vec<F>| {
        let f: Vec<F> = Rng::new(9).fs(1 << p.ln);
        let o = bare(U::exact(&p, &w, &f));
        let g = add(&f, &e);
        rate(n, |r| load(&p, &w, &[&o], &g, r.w()))
    };
    let any = Weak { any_chk: true, ..OK };
    near(
        "exact, one uniform point",
        ex(lp(4, Bin, Pts(2), 3, 1, 3, 0, Exact, One), OK, van((0..15).map(|i| i / 5 * 16 + i % 5), 16)),
        (5f64 / 16.).powi(3),
        (15f64 / 48.).powi(3),
        n,
    );
    let p = lp(4, Bin, Pts(2), 2, 1, 4, 0, Exact, Whole);
    let b = (8f64 / 32.).powi(2);
    near("exact, whole leaves", ex(p, OK, van((0..8).chain(32..38), 16)), 12. / 256., b, n);
    near(
        "fixed point of the leaf",
        ex(Lp { chk: First, ..p }, any, van((0..8).chain(16..23).map(|i| 2 * i), 16)),
        56. / 256.,
        b,
        n,
    );
    let e = van((0..8).chain(32..39), 32);
    near(
        "tree sized for n, slot 2n",
        ex(Lp { ln: 3, chk: One, ..p }, Weak { no_deg: true, ..OK }, e[..16].to_vec()),
        56. / 1024.,
        (8f64 / 64.).powi(2),
        n,
    );
    near("same, checked", ex(Lp { ln: 3, chk: One, ..p }, OK, e[..16].to_vec()), 0., (8f64 / 64.).powi(2), n);
    let p = lp(4, Bin, Inter(2), 2, 1, 4, 0, Exact, One);
    let mut e = vec![F::ZERO; 16];
    e[12] = F::ONE;
    near("one uniform symbol of an interleaved leaf", ex(p, any, e.clone()), 9. / 16., (4f64 / 32.).powi(2), n);
    near("same, whole leaf", ex(Lp { chk: Whole, ..p }, OK, e), 0., (4f64 / 32.).powi(2), n);
    near(
        "unequal strata (3 queries, 2 strata)",
        ex(lp(4, Bin, Pts(1), 2, 1, 4, 0, Exact, One), Weak { extra_q: 1, ..OK }, van((0..10).chain(16..21), 16)),
        500. / 4096.,
        (15f64 / 32.).powi(3),
        n,
    );
    let p = lp(3, Tern, Pts(1), 2, 1, 2, 0, Exact, One);
    let e = van((0..4).chain(9..12), 8);
    near(
        "positions mod 9 from 4 bits",
        ex(p, Weak { biased: true, ..OK }, e.clone()),
        48. / 256.,
        (7f64 / 18.).powi(2),
        n,
    );
    near("same, checked", ex(p, OK, e), 12. / 81., (7f64 / 18.).powi(2), n);
    // n not bound in d: tree of degree < 16 read as degree < 8
    let p = lp(4, Bin, Pts(1), 2, 1, 5, 0, Exact, One);
    let g: Vec<F> = Rng::new(3).fs(8);
    let f = add(&g, &van((0..8).chain(32..39), 16));
    for w in [Weak { n_free: true, ..OK }, OK] {
        let o = bare(U::exact(&p, &w, &f));
        near(
            if w.n_free { "size not bound in the root" } else { "same, checked" },
            rate(n, |r| load(&Lp { ln: 3, ..p }, &w, &[&o], &g, r.w())),
            if w.n_free { 56. / 1024. } else { 0. },
            1. / 64.,
            n,
        );
    }
    // product of two full sets into one slot
    let os = [0, 32].map(|s| bare(U::<F>::exact(&p, &OK, &van(s..s + 15, 16))));
    for w in [Weak { any_prod: true, ..OK }, OK] {
        near(
            if w.any_prod { "product, sizes unchecked" } else { "same, checked" },
            rate(n, |r| load(&p, &w, &[&os[0], &os[1]], &[F::ZERO; 16], r.w())),
            if w.any_prod { 225. / 1024. } else { 0. },
            1. / 16.,
            n,
        );
    }
    // three list members, chosen after the positions
    let f: Vec<F> = Rng::new(4).fs(16);
    let o = bare(U::exact(&p, &OK, &f));
    let c = Code { lk: 4, b: 4, t: 1 };
    let gs: Vec<Vec<F>> = (0..3).map(|i| add(&f, &van((8 * i..8 * i + 8).chain(32 + 8 * i..39 + 8 * i), 16))).collect();
    let all = encode(&refs(&gs), 4);
    let hw: Vec<F> = (0..256).map(|x| all[3 * x + x % 3]).collect();
    for w in [Weak { no_pin: true, ..OK }, OK] {
        let m = rate(n, |r| {
            let pf =
                prove(&p, &w, Role::Load, &[&o], &r.w(), &gs[0], &mut |x| Some(gs[(x[0].0 / 8).min(2)].clone())).pf;
            let a = verify::<F>(&p, &w, Role::Load, &[o.d(&p)], 4, pf).unwrap().0;
            gs.iter().any(|g| racc(&a, &hw, c, g))
        });
        near(
            if w.no_pin { "unpinned host row, list of 3" } else { "same, pinned" },
            m,
            if w.no_pin { 168. } else { 56. } / 1024.,
            1. / 16.,
            n,
        );
    }
    // pinned: g meets the pins and 13 leaves of an honest tree
    let p = lp(5, Bin, Pts(2), 2, 1, 4, 4, Stored, Whole);
    let f: Vec<F> = Rng::new(5).fs(32);
    let o = Obj::pinned(&p, &OK, U::exact(&p, &OK, &f), Z, &f);
    let mut s = pin_points::<F>(&p, &OK, &o.u.root, &Z);
    s.extend((0..14).chain(32..44).map(F::dom));
    let g = add(&f, &from_roots(&s, 32));
    near("stored handle, row that meets the pins", rate(n, |r| load(&p, &OK, &[&o], &g, r.w())), 42. / 256., 0.25, n);
    // canonical: two accepted polynomials under one d without pins (half/half word), none with pins; a second d for one
    // polynomial
    let g: Vec<F> = Rng::new(6).fs(32);
    for u in [0, 2] {
        let p = Lp { kind: Canon, u, h: 7, ..p };
        let (a, b) = (word(&p, &f), word(&p, &g));
        let o = Obj::pinned(
            &p,
            &OK,
            U::new(&p, &OK, (0..a.len()).map(|i| if i / 2 % 2 == 0 { a[i] } else { b[i] }).collect()),
            Z,
            &f,
        );
        near(
            &format!("half/half word, other side, pins {u}"),
            rate(n, |r| load(&p, &OK, &[&o], &g, r.w())),
            if u == 0 { 0.25 } else { 0. },
            (16f64 / 256.).powi(2),
            n,
        );
        near(
            &format!("half/half word, own side (allowed), pins {u}"),
            rate(n, |r| load(&p, &OK, &[&o], &f, r.w())),
            0.25,
            1.,
            n,
        );
    }
    // pin term in GF(2^16): U encodes g, g - f has n - 1 roots
    for (ln, u, n) in [(6, 1, 200000u64), (10, 2, 200000)] {
        let p = lp(ln, Bin, Inter(3), 2, 1, ln - 2, u, Stored, Whole);
        let k = 1 << ln;
        let f: Vec<F16> = Rng::new(7).fs(k);
        let g = add(&f, &van(1..k as u64, k));
        let t = U::exact(&p, &OK, &g);
        let m = rate(n, |r| {
            let s = r.w();
            pin_points::<F16>(&p, &OK, &t.root, &s).iter().all(|z| eval(&f, *z) == eval(&g, *z))
                && load(&p, &OK, &[&Obj::pinned(&p, &OK, t.clone(), s, &f)], &g, s)
        });
        near(
            &format!("GF(2^16), all pins missed, pins {u}"),
            m,
            ((k - 1) as f64 / 65536.).powi(u as i32),
            (k as f64 / 65536.).powi(u as i32),
            n,
        );
    }
}
