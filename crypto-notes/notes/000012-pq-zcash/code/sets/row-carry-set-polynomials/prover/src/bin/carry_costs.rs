//! carry_costs count|time b1 lam grind
use rowcarry::{
    field::*,
    hash::*,
    ops::*,
    pcs::*,
    poly::*,
    carry::*,
    stmt::{Rel::*, *},
};
use std::time::Instant;
fn best<R>(n: usize, mut f: impl FnMut() -> R) -> (R, f64) {
    let (mut b, mut o) = (1e9f64, None);
    for _ in 0..n {
        let t = Instant::now();
        let r = f();
        b = b.min(t.elapsed().as_secs_f64() * 1e3);
        o = Some(r);
    }
    (o.unwrap(), b)
}
fn go<F: Fld>(p: &Par, n: usize, lam: f64) {
    let mut r = Rng::new(1);
    let k = p.k();
    let mut all: Vec<F> = r.fs(k - 1);
    let raw = all.clone();
    all.sort_by_key(|x| x.to_w());
    let h = k / 2 - 1;
    let root = step(p, stmt(&[], 0, vec![]), &[], &[], 0).unwrap();
    let mk = |s: &[&[F]]| {
        step(
            p,
            stmt(&[&root], s.len(), s.iter().enumerate().map(|(i, x)| Base(i, x.to_vec(), Some(0))).collect()),
            &[&root],
            &[],
            s.len() as u64 + s.iter().map(|x| x[0].to_w()[0] >> 8).sum::<u64>(),
        )
        .unwrap()
    };
    let (a, b) = (&all[..h], &all[h..2 * h]);
    let (e, l1, r1, l2, r2, f1, f2) =
        (mk(&[]), mk(&[a]), mk(&[b]), mk(&[a, b]), mk(&[b, a]), mk(&[&all]), mk(&[&all, &all]));
    let (c, x): (F, F) = (r.f(), r.f());
    let s0: Vec<F> = all.iter().copied().filter(|t| !(c * *t).tr()).collect();
    let run = |name: &str, ch: &[&Obj<F>], ny, rels, ev: &[Ref]| {
        let mut st = stmt(ch, ny, rels);
        let (_, te) = best(n, || st.e = ev.iter().map(|e| (*e, x, eval(&ch[e.0].com.m[e.1], x))).collect());
        let ((y, l), tw) = best(n, || witness(p, &st, ch, &[s0.clone()]).unwrap());
        let (t, mut ph) = (trace(p, 5), [1e9f64; 6]);
        // The honest prover, as in ops::step: `reuse` only selects a faster way to compute the same codewords.
        let (o, _) = best(n, || {
            let o =
                prove(p, st.clone(), ch, t.clone(), y.clone(), l.clone(), &Cheat { reuse: true, ..Default::default() })
                    .unwrap();
            for (a, b) in ph.iter_mut().zip(PH.with(|c| c.get())) {
                *a = a.min(b)
            }
            o
        });
        let ((v, cn), tv) = best(n, || counted(|| verify(p, &o.st, &o.pf)));
        assert_eq!(v.unwrap(), o.h);
        let w = Wire::new(&o);
        if n == 1 {
            println!(
                "{name}: calls {} mul {} sel {} swap {} proof {} wire {}",
                cn[0],
                cn[1] + cn[2] + cn[3],
                cn[4],
                cn[5],
                32 * o.pf.len(),
                w.bytes()
            )
        } else {
            let tt = best(n, || takeover(p, w.clone()).unwrap()).1;
            let td = best(n, || decide(p, &o.h, o.com.m.clone()).unwrap()).1;
            println!(
                "{name}: rows {} witness {:.2} phases {:.2?} after-trace {:.2} verify {tv:.2} takeover {tt:.1} decide {td:.1}",
                o.h.ty.len(),
                tw + te,
                ph,
                tw + te + ph[1..].iter().sum::<f64>()
            )
        }
        o
    };
    run("base 0", &[], 0, vec![], &[]);
    run("base 13", &[], 1, vec![Base(0, a[..13].to_vec(), None)], &[]);
    run("base 8191", &[], 1, vec![Base(0, all.clone(), None)], &[]);
    run("1 child, 0 sets", &[&e], 0, vec![], &[]);
    run("pass 1", &[&l1], 1, vec![Copy(0, (0, 3))], &[]);
    let cp = || vec![Copy(0, (0, 3)), Copy(1, (0, 4))];
    run("pass 2", &[&l2], 2, cp(), &[]);
    run("drop 2", &[&l2], 0, vec![], &[]);
    run("drop 2 + 2 eval", &[&l2], 0, vec![], &[(0, 3), (0, 4)]);
    run("pass 2 + 1 eval", &[&l2], 2, cp(), &[(0, 3)]);
    for j in [1, 13] {
        run(
            &format!("2 x insert {j}"),
            &[&l2],
            2,
            vec![Insert(0, (0, 3), b[..j].to_vec()), Insert(1, (0, 4), a[..j].to_vec())],
            &[],
        );
    }
    run("2 children, 0 sets", &[&e, &e], 0, vec![], &[]);
    run("1 union", &[&l1, &r1], 1, vec![Union(0, (0, 3), (1, 3))], &[]);
    let u = run("2 unions", &[&l2, &r2], 2, vec![Union(0, (0, 3), (1, 3)), Union(1, (0, 4), (1, 4))], &[]);
    run("1 diff", &[&f1, &r1], 1, vec![Diff(0, (0, 3), (1, 3))], &[]);
    run("2 diffs", &[&f2, &r2], 2, vec![Diff(0, (0, 3), (1, 3)), Diff(1, (0, 4), (1, 4))], &[]);
    run("split", &[&f1], 2, vec![Split(0, 1, (0, 3))], &[]);
    let q = run(
        "one-hint partition",
        &[&f1],
        4,
        vec![Split(0, 1, (0, 3)), Part1(0, 2, c, false), Part1(1, 3, c, true)],
        &[],
    );
    run("consumer of one-hint partition", &[&q], 1, vec![Copy(0, (0, 3))], &[]);
    if n == 1 {
        run("2 equal", &[&l2, &r2], 0, vec![Equal((0, 3), (1, 4)), Equal((0, 4), (1, 3))], &[]);
        let q = run(
            "two-hint partition",
            &[&f1],
            6,
            vec![Split(0, 1, (0, 3)), Part2(0, 2, 3, c, false), Part2(1, 4, 5, c, true)],
            &[],
        );
        run("consumer of two-hint partition", &[&q], 1, vec![Copy(0, (0, 3))], &[]);
    }
    let sa = [r.w(), r.w()];
    let cc = close_c(&u.h.root, &sa);
    let tl = |b: usize, f: &[usize], s| {
        let mut b = b;
        Tail {
            lv: f
                .iter()
                .map(|&f| {
                    b += f - s;
                    (f, b, queries(lam, b))
                })
                .collect(),
            g: p.g,
        }
    };
    for f in [&[3, 3][..], &[4]] {
        for s in [1, 2] {
            let mut p = p.clone();
            p.tail = tl(p.c1.b, f, s);
            let p = &p;
            for ns in [0, 2] {
                let ((d, y), to) =
                    (close_outer(p, &all[..2 * h], &cc).unwrap(), best(n, || close_outer(p, &raw, &cc)).1);
                let ex = &[(3, d, y), (4, d, y)][..ns];
                let (pf, tp) = best(n, || close_prove(p, &u, ex, &sa));
                let ((v, cn), tv) = best(n, || counted(|| close_inner(p, &u.h, ex, &cc, &sa, &pf)));
                v.unwrap();
                println!(
                    "export {ns} sets {:?}: calls {} mul {} sel {} proof {} prove {tp:.1} inner {tv:.2} outer {to:.2}",
                    p.tail.lv,
                    cn[0],
                    cn[1],
                    cn[4],
                    32 * pf.len()
                );
            }
        }
    }
    let (c0, tc) = best(n, || Com::new(trace::<F>(p, 1), p.c0));
    let pt = r.fs(18);
    let v = mle(&c0.m.concat(), &pt);
    let tm = [(F::ONE, some(&pt))];
    for f in [&[3, 3][..], &[4, 3], &[4], &[5]] {
        for s in [0, 1] {
            let t = tl(p.c0.b, f, s);
            let (pf, tp) = best(n, || {
                let mut tr = Tr::new(Z, vec![]);
                tail_prove(&mut tr, &c0, p.c0, &tm, &t);
                tr.pf
            });
            let (v, cn) = counted(|| tail_verify(&mut Tr::new(Z, pf.clone()), c0.tree.root, 16, p.c0, &tm, v, &t));
            v.unwrap();
            println!(
                "closed trace opening {:?}: calls {} mul {} sel {} proof {} commit {tc:.1} open {tp:.1}",
                t.lv,
                cn[0],
                cn[1],
                cn[4],
                32 * pf.len()
            );
        }
    }
    if n > 1 {
        let v: Vec<F> = r.fs(4096);
        let ns = |t: f64| t * 1e6 / 409600.;
        println!(
            "ns: mul {:.2} mulk {:.2} dot {:.2}",
            ns(best(9, || {
                let mut o = v.clone();
                for i in 0..100 {
                    for x in o.iter_mut() {
                        *x = *x * v[i]
                    }
                }
                o
            })
            .1),
            ns(best(9, || {
                let mut o = v.clone();
                for i in 0..100 {
                    for x in o.iter_mut() {
                        *x = x.mulk(99 + i)
                    }
                }
                o
            })
            .1),
            ns(best(9, || (0..100).fold(F::ZERO, |s, i| s + F::dot(&v, &all[i..]))).1)
        );
        let f = from_roots(&all, k);
        println!("ms: digest tree {:.1}", best(9, || Com::new(vec![f.clone()], p.c1)).1);
        println!(
            "ms: product tree 8191 {:.2}, 4095 {:.2}; norm hint {} {:.2}; list hash {:.2}",
            best(9, || from_roots(&all, k)).1,
            best(9, || from_roots(a, k)).1,
            s0.len(),
            best(9, || norm_hint(&s0, F::ONE, c, F::ZERO, k)).1,
            best(9, || list_hash(&s0.iter().chain(&s0).copied().collect::<Vec<_>>())).1
        );
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 5 || a[1] != "count" && a[1] != "time" {
        eprintln!("usage: carry_costs count|time b1 lam grind");
        std::process::exit(2)
    }
    let u = |i: usize| a[i].parse::<usize>().unwrap();
    let p = Par::real(u(2), u(3), u(4) as u32);
    println!("## {:?} {:?} grind {}", p.c0, p.c1, p.g);
    if a[1] == "count" { go::<C<F256>>(&p, 1, (u(3) - u(4)) as f64) } else { go::<F256>(&p, 5, (u(3) - u(4)) as f64) }
}
