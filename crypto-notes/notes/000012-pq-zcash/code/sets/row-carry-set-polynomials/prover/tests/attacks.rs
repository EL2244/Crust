//! Each attack: accepted on the weakened variant, rejected by the protocol. Then success rates against the bounds.
use rayon::prelude::*;
use rowcarry::{
    field::*,
    hash::*,
    ops::*,
    pcs::*,
    poly::*,
    carry::*,
    stmt::{Rel::*, *},
};
type F = F256;
const Y0: usize = 2;
const Y1: usize = 3; // first row of Y without and with children
fn forge<F: Fld>(p: &Par, st: Stmt<F>, ch: &[&Obj<F>], y: Vec<Vec<F>>, s: u64, c: &Cheat<F>) -> Res<Obj<F>> {
    let n = st.off(p) + y.len();
    prove(p, st, ch, trace(p, s), y, vec![None; n], c)
}
fn base<F: Fld>(p: &Par, sets: &[Vec<F>], s: u64, w2: Option<&dyn Fn(&mut Vec<F>)>) -> Obj<F> {
    let st = stmt(&[], sets.len(), sets.iter().enumerate().map(|(i, x)| Base(i, x.clone(), None)).collect());
    let (y, l) = witness(p, &st, &[], &[]).unwrap();
    prove(p, st, &[], trace(p, s), y, l, &Cheat { w2, ..Default::default() }).unwrap()
}
fn rate(n: u64, f: impl Fn(u64) -> Res<()> + Sync) -> f64 {
    (0..n).into_par_iter().filter(|&s| f(s).is_ok()).count() as f64 / n as f64
}
fn both(name: &str, p: &Par, w: Weak, n: u64, lo: f64, f: impl Fn(&Par, u64) -> Res<()> + Sync) {
    let mut q = p.clone();
    q.weak = w;
    let (a, b) = (rate(n, |s| f(&q, s)), rate(n, |s| f(p, s)));
    println!("{name}: weakened {a:.4}, protocol {b:.4} of {n} ({:?})", f(p, 0).err());
    assert!(a >= lo && b == 0.);
}
fn toy() -> Par {
    Par::toy(4, 4, 59)
}
fn no<F>() -> Cheat<'static, F> {
    Cheat::default()
}
fn wk() -> Weak {
    Weak::default()
}

#[test]
fn sent_values() {
    let w = Weak { unabsorbed: true, ..wk() };
    let diff = |m: usize| {
        move |p: &Par, s: u64| {
            let mut r = Rng::new(s);
            let c = base(
                p,
                &[r.fs(5), r.fs(3)],
                s,
                Some(&|w: &mut Vec<F>| {
                    for l in w.chunks_mut(4).step_by(m) {
                        l[2] = F::ZERO;
                        l[3] = F::ZERO;
                    }
                }),
            );
            let o = forge(
                p,
                stmt(&[&c], 1, vec![Diff(0, (0, Y0), (0, Y0 + 1))]),
                &[&c],
                vec![from_roots(&r.fs(9), p.k())],
                s,
                &Cheat { fix_a: true, bad_trace: true, ..no() },
            )?;
            accept(p, &[&c, &o])
        }
    };
    both("sent values not absorbed: Diff, 10% planted zeros, false trace too", &toy(), w, 300, 0.98, diff(10));
    both("sent values not absorbed: Diff, 2%", &toy(), w, 300, 0.6, diff(50));
    both("sent values not absorbed: Diff, real size", &Par::real(4, 128, 0), w, 4, 1., diff(10));
    both("sent values not absorbed: Split", &toy(), w, 300, 1., |p, s| {
        let mut r = Rng::new(s);
        let c = base::<F>(p, &[r.fs(5)], s, None);
        let o = forge(
            p,
            stmt(&[&c], 2, vec![Split(0, 1, (0, Y0))]),
            &[&c],
            vec![from_roots(&r.fs(2), 16), from_roots(&r.fs(3), 16)],
            s,
            &Cheat { fix_a: true, ..no() },
        )?;
        accept(p, &[&c, &o])
    });
}
#[test]
fn types_and_binding() {
    let w = Weak { untyped: true, ..wk() };
    both("dead row read as a set", &toy(), w, 50, 1., |p, s| {
        let l: Vec<F> = Rng::new(s).fs(4);
        let f = from_roots(&l, 16);
        let c = forge(p, stmt(&[], 1, vec![]), &[], vec![f.clone()], s, &no())?;
        let o = forge(p, stmt(&[&c], 1, vec![Copy(0, (0, Y0))]), &[&c], vec![f], s, &no())?;
        accept(p, &[&c, &o])?;
        export(p, &o, Y1, &l, &[Z; 2])
    });
    for (name, row) in [("folded row read as a set", 0), ("hint row read as a set", Y0 + 1)] {
        both(name, &toy(), w, 20, 1., |p, s| {
            let c = step(p, stmt(&[], 2, vec![Base(0, vec![], Some(0)), Part1(0, 1, F::ONE, false)]), &[], &[], s)?;
            let o = forge(p, stmt(&[&c], 1, vec![Copy(0, (0, row))]), &[&c], vec![c.com.m[row].clone()], s, &no())?;
            accept(p, &[&c, &o])
        });
    }
    both("zero dead row, Diff(0,0) = anything", &toy(), w, 50, 1., |p, s| {
        let c = step(p, stmt(&[], 1, vec![]), &[], &[], s)?;
        let o = forge(
            p,
            stmt(&[&c], 1, vec![Diff(0, (0, Y0), (0, Y0))]),
            &[&c],
            vec![from_roots(&Rng::new(s).fs::<F>(7), 16)],
            s,
            &no(),
        )?;
        accept(p, &[&c, &o])
    });
    both("constants not absorbed", &toy(), Weak { unbound: true, ..wk() }, 50, 1., |p, s| {
        let mut r = Rng::new(s);
        let (f, t) = (from_roots(&r.fs(6), 16), r.f::<F>());
        let mut o = forge(p, stmt(&[], 1, vec![Base(0, vec![t, t], None)]), &[], vec![f.clone()], s, &no())?;
        o.st.rels[0] = Base(0, vec![t, o.zeta + eval(&f, o.zeta) * (o.zeta + t).inv()], None);
        accept(p, &[&o])
    });
    let p = toy();
    let c = base::<F>(&p, &[vec![]], 0, None);
    let mut st = stmt(&[&c], 0, vec![]);
    st.depth = 1;
    assert_eq!(st.types(&p), Err("depth"));
}
#[test]
fn root_is_not_a_name() {
    let p = Par::toy(4, 4, 4);
    let mut r = Rng::new(1);
    let (s0, s1): (Vec<F>, Vec<F>) = (r.fs(4), r.fs(6));
    let (a, b) = (base(&p, &[s0.clone()], 1, None), base(&p, &[s1.clone()], 2, None));
    let mix = |w: &mut Vec<F>| {
        for i in 0..w.len() {
            w[i] = if i / 3 % 2 == 0 { a.com.w[i] } else { b.com.w[i] }
        }
    };
    let (x, y) = (base(&p, &[s0], 1, Some(&mix)), base(&p, &[s1], 2, Some(&mix)));
    assert!(
        check_dag(&p, &[&x, &y]).is_ok() && x.h.root == y.h.root && x.h != y.h && takeover(&p, Wire::new(&x)).is_err()
    );
    let mut z = x.clone();
    z.com.m = y.com.m.clone();
    let go = |c: &Obj<F>| {
        rate(8000, |s| {
            accept(
                &p,
                &[c, &forge(&p, stmt(&[c], 1, vec![Copy(0, (0, Y0))]), &[c], vec![c.com.m[Y0].clone()], s, &no())?],
            )
        })
    };
    let v = [go(&x), go(&y), go(&z)];
    println!(
        "one root, two sets, t = 4: consumer passes {v:?} (2^-t = 0.0625; third = first handle with second witness)"
    );
    assert!(v[0] > 0.05 && v[1] > 0.05 && v[2] == 0.);
}
#[test]
fn split_scale() {
    let p = toy();
    let mut r = Rng::new(1);
    let s: Vec<F> = r.fs(6);
    let (c, k) = (base(&p, &[s.clone()], 1, None), r.f::<F>());
    let sc = |l: &[F], k: F| from_roots(l, 16).iter().map(|x| *x * k).collect();
    let mut o = forge(
        &p,
        stmt(&[&c], 2, vec![Split(0, 1, (0, Y0))]),
        &[&c],
        vec![sc(&s[..2], k), sc(&s[2..], k.inv())],
        1,
        &no(),
    )
    .unwrap();
    o.lists[Y1] = Some(s[..2].to_vec());
    o.lists[Y1 + 1] = Some(s[2..].to_vec());
    assert!(
        accept(&p, &[&c, &o]).is_ok()
            && export(&p, &o, Y1, &s[..2], &[Z; 2]).is_err()
            && takeover(&p, Wire::new(&o)).is_err()
    );
}
#[test]
fn degree_bound() {
    let w = Weak { nodeg: true, ..wk() };
    let mut p = Par::toy(8, 2, 59);
    p.c1.b = 1;
    both("Union at rate 1/2, O = 0", &p, w, 100, 0.6, zero_union::<F>);
    both("Insert of the whole domain, O = 0", &toy(), w, 50, 1., |p, s| {
        let c = base::<F>(p, &[vec![]], s, None);
        accept(
            p,
            &[
                &c,
                &forge(
                    p,
                    stmt(&[&c], 1, vec![Insert(0, (0, Y0), (0..256).map(F::dom).collect())]),
                    &[&c],
                    vec![vec![F::ZERO; 16]],
                    s,
                    &no(),
                )?,
            ],
        )
    });
}
/// L, R fill 2k-2 domain points; O = 0 agrees with L R there.
fn zero_union<F: Fld>(p: &Par, s: u64) -> Res<()> {
    let k = p.k() as u64;
    let d = |i: u64| F::dom(i << (p.c1.b - 1));
    let c = base(p, &[(1..k).map(d).collect(), (k + 1..2 * k).map(d).collect()], s, None);
    accept(
        p,
        &[
            &c,
            &forge(
                p,
                stmt(&[&c], 1, vec![Union(0, (0, Y0), (0, Y0 + 1))]),
                &[&c],
                vec![vec![F::ZERO; p.k()]],
                s,
                &no(),
            )?,
        ],
    )
}
#[test]
fn partition_duplicates() {
    let go = |p: &Par, s: u64, two: bool| {
        let mut r = Rng::new(s);
        let a: F = r.f();
        let x = loop {
            let x: F = r.f();
            if (a * x).tr() {
                break x;
            }
        };
        let c = step(p, stmt(&[], 1, vec![Base(0, vec![x], Some(0))]), &[], &[], s)?;
        let u = step(p, stmt(&[&c], 1, vec![Union(0, (0, Y0), (0, Y0))]), &[&c], &[], s)?;
        let o = if two {
            let (st, one) = (stmt(&[&u], 4, vec![Split(0, 1, (0, Y1)), Part2(0, 2, 3, a, false)]), from_roots(&[], 16)); // the pin of J is chosen to satisfy Psi
            forge(
                p,
                st,
                &[&u],
                vec![u.com.m[Y1].clone(), one.clone(), one.clone(), one],
                s,
                &Cheat { pins: Some(&|z, q| q[6] = (q[5] * q[5] + q[5] + a * z) * q[3].inv()), ..no() },
            )?
        } else {
            let mut st = stmt(&[&u], 4, vec![Split(0, 1, (0, Y1)), Part1(0, 2, a, false), Part1(1, 3, a, true)]);
            st.ey.push((1, x, F::ONE));
            step(p, st, &[&u], &[vec![x, x]], s)?
        };
        accept(p, &[&c, &u, &o])
    };
    both(
        "Union(S,S) routes x to the wrong side, NonMem(x) holds",
        &toy(),
        Weak { dup: true, ..wk() },
        50,
        1.,
        |p, s| go(p, s, false),
    );
    assert_eq!(rate(50, |s| go(&toy(), s, true)), 0.);
    assert_eq!(go(&toy(), 0, true), Err("acc claim"));
}
#[test]
fn shared_positions() {
    both(
        "half-and-half word, t = 3 (4^-t = 0.0156)",
        &Par::toy(3, 8, 3),
        Weak { indep: true, ..wk() },
        5000,
        0.011,
        |p, s| {
            let mut r = Rng::new(s);
            let (f, g) = (from_roots(&r.fs::<F>(1), 8), r.fs(1));
            let e = encode(&[&f], 8);
            let c = base(
                p,
                &[g],
                s,
                Some(&|w: &mut Vec<F>| {
                    for (i, l) in w.chunks_mut(3).enumerate().step_by(2) {
                        l[2] = e[i];
                    }
                }),
            );
            accept(p, &[&c, &forge(p, stmt(&[&c], 1, vec![Copy(0, (0, Y0))]), &[&c], vec![f.clone()], s, &no())?])
        },
    );
}
#[test]
fn export_binding() {
    let sa = [[1; 4], [2; 4]];
    let last = |s: &mut Vec<F>, z: F, y: F| {
        s.pop();
        let t = z + y * eval(&from_roots(s, 16), z).inv();
        s.push(t)
    };
    both("export z without d", &toy(), Weak { close_nod: true, ..wk() }, 50, 1., |p, s| {
        let mut r = Rng::new(s);
        let (c, mut l) = (base(p, &[r.fs(5)], s, None), r.fs(7));
        let z = close_z(p, &close_c(&c.h.root, &sa), &list_hash(&l));
        last(&mut l, z, eval(&c.com.m[Y0], z));
        export(p, &c, Y0, &l, &sa)
    });
    both("export z without the root", &toy(), Weak { close_noc: true, ..wk() }, 50, 1., |p, s| {
        let mut r = Rng::new(s);
        let (l, mut m) = (r.fs(7), r.fs(5));
        let z = close_z(p, &Z, &list_hash(&l));
        last(&mut m, z, eval(&from_roots(&l, 16), z));
        export(p, &base(p, &[m], s, None), Y0, &l, &sa)
    });
    both("export slot type", &toy(), Weak { close_slot: true, ..wk() }, 50, 1., |p, s| {
        let l: Vec<F> = Rng::new(s).fs(4);
        export(p, &forge(p, stmt(&[], 1, vec![]), &[], vec![from_roots(&l, 16)], s, &no())?, Y0, &l, &sa)
    });
}
#[test]
fn false_step_survives_no_depth() {
    let p = toy();
    let mut r = Rng::new(3);
    let c = base::<F>(&p, &[r.fs(9), r.fs(9)], 0, None);
    let u = |o| stmt(&[&c], 1, vec![Union(o, (0, Y0), (0, Y0 + 1))]);
    assert_eq!(step(&p, u(0), &[&c], &[], 0).err(), Some("overflow"));
    let l = r.fs(3);
    for (y, bad) in [
        (interp(16, |x| c.com.w[4 * x as usize + 2] * c.com.w[4 * x as usize + 3]), false),
        (from_roots(&l, 16), false),
        (c.com.m[Y0].clone(), true),
    ] {
        let mut v = vec![
            forge(
                &p,
                if bad { stmt(&[&c], 1, vec![Copy(0, (0, Y0))]) } else { u(0) },
                &[&c],
                vec![y.clone()],
                1,
                &Cheat { bad_trace: bad, ..no() },
            )
            .unwrap(),
        ];
        for i in 0..60 {
            let q = v.last().unwrap();
            let o = forge(&p, stmt(&[q], 1, vec![Copy(0, (0, Y1))]), &[q], vec![y.clone()], i, &no()).unwrap();
            v.push(o);
            assert_eq!(accept(&p, &[&c].into_iter().chain(&v).collect::<Vec<_>>()), Err("acc claim"));
        }
        assert!(export(&p, &v[60], Y1, if bad { c.lists[Y0].as_ref().unwrap() } else { &l }, &[Z; 2]).is_err());
    }
}
#[test]
fn rates() {
    let show = |n: &str, m: f64, e: f64, b: f64, t: f64| {
        println!("rate {n}: measured {m:.2e}, attack expects {e:.2e}, bound {b:.2e}");
        let s = 5. * (e / t).sqrt();
        assert!((m - e).abs() < s && m < b + s);
    };
    fn false_eval<F: Fld>(p: &Par, s: u64, g1: bool) -> Res<()> {
        let mut r = Rng::new(s);
        let c = base::<F>(p, &[vec![F::ONE]], s, None);
        let mut st = stmt(&[&c], 0, vec![]);
        let x = r.f();
        st.e.push(((0, Y0), x, x));
        let k = p.k();
        let f = |u: &[F], w: &[F], cl: F| {
            let (g, z) = (
                interp(k, |x| u[x as usize]),
                from_roots(&(1..k as u64).map(|i| F::dom(i << p.c1.b)).collect::<Vec<_>>(), k),
            );
            let c = (cl + F::dot(&g, w)) * F::dot(&z, w).inv();
            g.iter().zip(z).map(|(a, b)| *a + c * b).collect()
        };
        accept(
            p,
            &[&c, &forge(p, st, &[&c], vec![], s, &Cheat { g1: if g1 { Some(&f) } else { None }, sc: !g1, ..no() })?],
        )
    }
    for (b, t) in [(2, 2), (2, 4), (2, 8), (3, 3), (4, 2)] {
        let p = Par::toy(5, b, t);
        let (n, a) = ((32 << b) as f64, alpha(b).powi(t as i32));
        show(
            &format!("Union O=0, b {b} t {t}"),
            rate(20000, |s| zero_union::<F>(&p, s)),
            (62. / n).powi(t as i32),
            a,
            2e4,
        );
        show(
            &format!("false Eval via g^1, b {b} t {t}"),
            rate(20000, |s| false_eval::<F>(&p, s, true)),
            (31. / n).powi(t as i32),
            a,
            2e4,
        );
    }
    let (p, n, q) = (Par::toy(3, 2, 1), 1000000, 65536.); // GF(2^16), per list member
    show("sumchecks, 2 + 5 rounds", rate(n, |s| false_eval::<F16>(&p, s, false)), 16. / q, 22. / q, n as f64);
    let l = |e: u16| (1..7).chain([e]).map(F16).collect::<Vec<_>>();
    show(
        "Psi at zeta, degree 7",
        rate(n, |s| {
            accept(
                &p,
                &[&forge(&p, stmt(&[], 1, vec![Base(0, l(7), None)]), &[], vec![from_roots(&l(8), 8)], s, &no())?],
            )
        }),
        6. / q,
        7. / q,
        n as f64,
    );
    // the closing coins are a function of the object and z, so the runs range over 64 objects
    let c: Vec<_> = (0..64).map(|i| base(&p, &[l(7)], i, None)).collect();
    show(
        "export, degree 7",
        rate(n, |s| export(&p, &c[s as usize % 64], Y0, &l(8), &[[s; 4], Z])),
        12. / q,
        20. / q,
        n as f64,
    );
}

/// Control: over a planted word a true Diff passes when no point is planted, a false one does not; the tail has the
/// same tolerance.
#[test]
fn planted_word_control() {
    let p = &Par::toy(4, 6, 4);
    let go = |truth: bool, close: bool| {
        rate(4000, |s| {
            let l: Vec<F> = Rng::new(s).fs(6);
            let c = base(
                p,
                &[l[..5].to_vec(), l[..2].to_vec()],
                s,
                Some(&|w: &mut Vec<F>| {
                    for l in w.chunks_mut(4).step_by(4) {
                        l[2] = F::ZERO;
                        l[3] = F::ZERO;
                    }
                }),
            );
            let o = if truth { &l[2..5] } else { &l[3..] };
            if close {
                return export(p, &c, Y0 + 1, if truth { &l[..2] } else { &l[1..3] }, &[Z; 2]);
            }
            accept(
                p,
                &[
                    &c,
                    &forge(
                        p,
                        stmt(&[&c], 1, vec![Diff(0, (0, Y0), (0, Y0 + 1))]),
                        &[&c],
                        vec![from_roots(o, 16)],
                        s,
                        &Cheat { fix_a: true, ..no() },
                    )?,
                ],
            )
        })
    };
    let v = [go(true, false), go(false, false), go(true, true), go(false, true)];
    println!("25% planted, t = 4: true/false Diff, true/false export {v:?} (0.75^4 = 0.316)");
    assert!(v[0] > 0.28 && v[0] < 0.35 && v[2] > 0.28 && v[2] < 0.35 && v[1] == 0. && v[3] == 0.);
}
#[test]
fn each_check_fires() {
    let p = &toy();
    let mut r = Rng::new(1);
    let (l, a): (Vec<F>, F) = (r.fs(4), r.f());
    let ty = |ch: &[&Obj<F>], n, x| stmt(ch, n, x).types(p).err().unwrap();
    let o =
        forge(p, stmt(&[], 1, vec![Base(0, l[..3].to_vec(), None)]), &[], vec![from_roots(&l, 16)], 1, &no()).unwrap();
    assert_eq!(export(p, &o, Y0, &l, &[Z; 2]), Err("psi"));
    let u = step(p, stmt(&[&o], 0, vec![]), &[&o], &[], 1).unwrap();
    assert_eq!(accept(p, &[&u]), Err("unknown child"));
    let mut q = u.pf.clone();
    q.push(Z);
    assert_eq!(verify(p, &u.st, &q).err(), Some("long proof"));
    let mut st = u.st.clone();
    st.ch[0].rho.pop();
    assert_eq!(verify(p, &st, &u.pf).err(), Some("acc shape"));
    st = u.st.clone();
    st.e.push(((0, 0), a, a));
    assert_eq!(verify(p, &st, &u.pf).err(), Some("type: not a set"));
    st = o.st.clone();
    st.depth = u32::MAX;
    assert_eq!(st.types(p), Err("depth"));
    assert_eq!(ty(&[], 254, vec![]), "rows");
    assert_eq!(ty(&[], 1, vec![Base(0, r.fs(16), None)]), "size");
    assert_eq!(ty(&[&o], 1, vec![Split(0, 0, (0, Y0))]), "row defined twice");
    assert_eq!(ty(&[], 1, vec![Base(0, vec![a, a], Some(0))]), "distinct");
    assert_eq!(ty(&[], 2, vec![Base(0, vec![], Some(0)), Part1(0, 1, F::ZERO, false)]), "a = 0");
    let c = base(p, &[l[..2].to_vec(), l[2..].to_vec()], 1, None);
    assert_eq!(step(p, stmt(&[&c], 0, vec![Equal((0, Y0), (0, Y0 + 1))]), &[&c], &[], 1).err(), Some("equal"));
    assert_eq!(close_inner(p, &o.h, &[(Y0, Z, a)], &Z, &[Z; 2], &[]), Err("c"));
    assert_eq!(close_outer(p, &r.fs::<F>(16), &Z).err(), Some("size"));
    assert_eq!(Tr::new(Z, vec![Z]).points(20, false, &[]).err(), Some("grind"));
    both("one element under two contiguous ranges", p, Weak { dup: true, ..wk() }, 20, 1., |p, s| {
        let x = F::tr_one() * a.inv();
        let c = step(p, stmt(&[], 2, vec![Base(0, vec![x], Some(0)), Base(1, vec![x], Some(1))]), &[], &[], s)?;
        let u = step(p, stmt(&[&c], 1, vec![Union(0, (0, Y0), (0, Y0 + 1))]), &[&c], &[], s)?;
        let mut st = stmt(&[&u], 4, vec![Split(0, 1, (0, Y1)), Part1(0, 2, a, false), Part1(1, 3, a, true)]);
        st.ey.push((1, x, F::ONE));
        accept(p, &[&c, &u, &step(p, st, &[&u], &[vec![x, x]], s)?])
    });
}
