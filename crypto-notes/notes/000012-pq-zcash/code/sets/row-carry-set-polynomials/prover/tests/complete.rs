use rowcarry::{
    field::*,
    ops::*,
    poly::*,
    carry::*,
    stmt::{Rel::*, *},
};
fn sorted<F: Fld>(mut v: Vec<F>) -> Vec<F> {
    v.sort_by_key(|x| x.to_w());
    v
}
/// Random DAG: most steps reuse the deepest node (depth grows) and up to two arbitrary ones, with several relations per
/// step.
fn dag<F: Fld>(p: &Par, steps: usize, seed: u64) -> [usize; 10] {
    let mut r = Rng::new(seed);
    let (k, mut os, mut ep, mut seen) = (p.k(), Vec::<Obj<F>>::new(), 0, [0; 10]);
    let el = |r: &mut Rng, n: usize| -> Vec<F> {
        (0..n).map(|_| if r.below(4) == 0 { F::dom(r.below(k << p.c1.b) as u64) } else { r.f() }).collect()
    }; // a quarter of the elements lie in D1
    let mut once = std::collections::HashSet::new();
    while os.len() < steps {
        let n = os.len();
        let nc = if n < 2 || r.below(12) == 0 { 0 } else { 1 + r.below(3) };
        let deep = (0..n).max_by_key(|&i| (os[i].h.depth, i));
        let ch: Vec<&Obj<F>> = (0..nc).map(|i| &os[if i == 0 { deep.unwrap() } else { r.below(n) }]).collect();
        let sets = ch
            .iter()
            .enumerate()
            .flat_map(|(c, o)| {
                o.h.ty
                    .iter()
                    .enumerate()
                    .filter(|t| matches!(t.1, Ty::Set | Ty::Uniq(..)) && o.lists[t.0].is_some())
                    .map(move |t| (c, t.0))
            })
            .collect::<Vec<Ref>>();
        let li = |x: Ref| ch[x.0].lists[x.1].clone().unwrap();
        let (mut st, mut first, mut used) = (stmt(&ch, 0, vec![]), vec![], vec![]);
        for _ in 0..1 + r.below(3) {
            let o = st.ny;
            let op = if sets.is_empty() { 0 } else { r.below(10) };
            let (a, b) = if op > 0 { (sets[r.below(sets.len())], sets[r.below(sets.len())]) } else { ((0, 0), (0, 0)) };
            let rel = match op {
                0 => {
                    let m = r.below(k / 2);
                    let mut s = sorted(el(&mut r, m));
                    s.dedup();
                    ep += 1;
                    let u = r.below(3) > 0;
                    if u {
                        s.retain(|t| once.insert(t.to_w()))
                    } else {
                        ep -= 1
                    }
                    vec![Base(o, s, u.then_some(ep))]
                }
                1 if li(a).len() + li(b).len() < k => vec![Union(o, a, b)],
                2 if minus(&li(a), &li(b)).is_some() => vec![Diff(o, a, b)],
                3 if li(a).len() + 2 < k => vec![Insert(o, a, el(&mut r, 2))],
                4 => vec![Copy(o, a)],
                5 if sorted(li(a)) == sorted(li(b)) => vec![Equal(a, b)],
                6 => {
                    first.push(li(a).into_iter().filter(|_| r.below(2) == 0).collect());
                    vec![Split(o, o + 1, a), Copy(o + 2, a)]
                }
                7 | 8 if matches!(ch[a.0].h.ty[a.1], Ty::Uniq(..)) => {
                    let c: F = r.f();
                    if c == F::ZERO {
                        continue;
                    }
                    first.push(li(a).into_iter().filter(|t| !(c * *t).tr()).collect());
                    if op == 7 {
                        vec![Split(o, o + 1, a), Part1(o, o + 2, c, false), Part1(o + 1, o + 3, c, true)]
                    } else {
                        vec![Split(o, o + 1, a), Part2(o + 1, o + 2, o + 3, c, true)]
                    }
                }
                9 => {
                    let l = li(a);
                    let x = if l.is_empty() || r.below(2) == 0 { r.f() } else { l[r.below(l.len())] };
                    let y = eval(&ch[a.0].com.m[a.1], x);
                    assert_eq!(y == F::ZERO, l.contains(&x));
                    st.e.push((a, x, y));
                    st.ny += r.below(2);
                    vec![]
                }
                _ => continue,
            };
            used.push(op);
            st.ny += [1, 1, 1, 1, 1, 0, 3, 4, 4, 0][op];
            st.rels.extend(rel);
        }
        if let Some(Base(o, s, _)) = st.rels.first() {
            if !s.is_empty() {
                st.ey.push((*o, s[0], F::ZERO));
            }
        }
        let mut o = step(p, st, &ch, &first, n as u64).unwrap();
        assert_eq!(verify(p, &o.st, &o.pf).unwrap(), o.h);
        for u in used {
            seen[u] += 1;
        }
        for (i, t) in o.h.ty.iter().enumerate() {
            if matches!(t, Ty::Set | Ty::Uniq(..)) {
                let l = o.lists[i].as_ref().unwrap();
                assert_eq!(o.com.m[i], from_roots(l, k));
                if r.below(4) == 0 {
                    let mut l = l.clone();
                    l.reverse();
                    let sa = [r.w(), r.w()];
                    export(p, &o, i, &l, &sa).unwrap();
                    l.push(r.f());
                    assert!(F::BITS < 64 || export(p, &o, i, &l, &sa).is_err());
                }
            }
        }
        if r.below(3) == 0 {
            let w = takeover(p, Wire::new(&o)).unwrap();
            assert!(w.com.w == o.com.w);
            o = w;
        }
        os.push(o);
    }
    assert!(os.iter().map(|o| o.h.depth).max().unwrap() as usize > steps / 2);
    accept(p, &os.iter().collect::<Vec<_>>()).unwrap();
    seen
}
#[test]
fn random_dags() {
    let mut s = [0; 10];
    for seed in 0..20 {
        let mut p = Par::toy(3 + seed as usize % 4, 2 + seed as usize % 3, 9);
        p.g = (seed % 3) as u32;
        if seed % 5 == 0 {
            p.c0.b += 2;
        }
        if seed % 4 == 1 {
            p.c0.lk -= 1;
        }
        let t = dag::<F256>(&p, 150, seed);
        for i in 0..10 {
            s[i] += t[i];
        }
    }
    println!("relations exercised {s:?}");
    assert!(s.iter().all(|x| *x > 20));
}
#[test]
fn real_size_chain() {
    dag::<F256>(&Par::real(4, 128, 0), 110, 7);
}
#[test]
fn every_word_matters() {
    let p = Par::toy(4, 3, 5);
    let mut r = Rng::new(5);
    let b = |r: &mut Rng, s| step(&p, stmt(&[], 1, vec![Base(0, r.fs(5), None)]), &[], &[], s).unwrap();
    let (l, q): (Obj<F256>, _) = (b(&mut r, 1), b(&mut r, 2));
    let o = step(&p, stmt(&[&l, &q], 3, vec![Union(0, (0, 2), (1, 2)), Split(1, 2, (0, 2))]), &[&l, &q], &[vec![]], 3)
        .unwrap();
    for i in 0..o.pf.len() {
        let mut x = o.clone();
        x.pf[i][2] ^= 1;
        assert!(accept(&p, &[&l, &q, &x]).is_err(), "{i}");
    }
}
