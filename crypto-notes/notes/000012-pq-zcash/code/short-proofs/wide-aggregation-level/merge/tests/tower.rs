//! The tree on small, insecure shapes: honest merges verify, and altered proofs, children, heights and matrices are refused.
use base::*; use merge::{recursion::*, *}; use prover::{circuit::*, field::F, prove::*};
const LEAF: [&str; 2] = [stamp::LEAF_TEST_799, stamp::LEAF_TEST_1471];
fn config(wide: bool) -> Config { let (merge, down) = if wide { ("14,100,1,0,0,0,128,7,12,10,0,4,9,5,0,4,6,4,0@12", vec!["13,100,1,0,0,0,128,7,12,6,0,4,9,4,0,3,7,3,0@16"]) } else { ("13,64,1,0,0,0,128,6,11,8,0,6,6,4,0@12", vec![]) };
    Config { merge, first: vec![4], upper: 4, down, pair: "12,64,1,0,0,0,64,6,10,8,0,6,5,4,0@11", last: "11,64,1,0,0,1,40,6,9,8,0,6,4,4,0@13" } }
fn inner(class: usize) -> narrow::circuit::Circuit { stamp::demo_circuit(LEAF[class / 2], class as u64).0 }
fn inner2(class: usize) -> narrow::circuit::Circuit { stamp::demo_circuit(LEAF[0], class as u64).0 } const X: Dg = [6; 4];
fn tower(wide: bool) -> Tower { let c = |k: usize| wallet::circuit(LEAF[k / 2], &inner(k)); Tower::new(vec![vec![c(0), c(1)], vec![c(2)]], &config(wide)) }
fn leaves(t: &Tower, class: usize, n: usize) -> Vec<Stamp> { let ci = inner(class); wallet::prove(t, &ci, n, |i| { let mut c = narrow::circuit::Cx::new(narrow::circuit::Mode::Witness, &ci.sh); stamp::demo(&mut c, class as u64, ci.sh.cap() - ci.sh.zb() - 1, i as u64); c.finish().0 }) }
fn ok(t: &Tower, s: &Stamp) -> bool { t.verify(&s.encode(), &s.active()) }
fn attack(name: &str, f: impl Fn() -> bool) { assert!(!f(), "{name}: accepted"); assert!(without(&[name], &f), "{name}: needs more"); }
#[test] fn wide() { run(true) } #[test] fn narrow() { run(false) }
fn run(wide: bool) { let t = tower(wide); let l = [leaves(&t, 0, 11), leaves(&t, 1, 10)].concat(); let dm = |s: &Stamp| t.r.node[s.agg.id].as_ref().unwrap().1;
    let (a, m, o) = (t.merge(0, &l[9..13], |_, _| {}).unwrap(), t.merge(0, &l, |_, _| {}).unwrap(), t.merge(1, &leaves(&t, 2, 3), |_, _| {}).unwrap()); assert!(a.height() == 1 && m.height() == 3 && m.active().len() == 21);
    let (mix, pair) = (t.step(t.ids.upper, &[&m, &o]).unwrap(), t.step(t.ids.pairs[0], &[&l[0], &l[20]]).unwrap()); let mut all = vec![a.clone(), m, o, t.step(t.ids.last, &[&t.step(t.ids.pair, &[&pair, &pair]).unwrap()]).unwrap(), t.step(t.ids.lift, &[&pair]).unwrap(), pair, mix];
    for id in t.closing() { all.push(t.step(id, &[all.last().unwrap()]).unwrap()); } let f = all.last().unwrap().clone(); assert!(f.height() == 10);
    let drop = f.active()[5]; let cut = Stamp { tree: f.tree.project(&mut |d| *d != drop), ..f.clone() }; assert!(ok(&t, &cut) && cut.active().len() == 23 && !t.verify(&f.encode(), &cut.active()));
    for s in &all { assert!(ok(&t, s) && decide_ref(&t.r, dm(s), &s.agg.acc) && s.agg.proof.len() >= min_len(&t.circuit(s.agg.id).sh));
        for i in 0..s.agg.acc.len() / 3 { let mut x = s.agg.acc.clone(); x[3 * i + i % 3] ^= 2; assert!(!decide(&t.r, dm(s), &x)); }
        for f in [(|a| a.id ^= 1) as fn(&mut Agg), |a| a.height += 1, |a| a.acc[0] ^= 1, |a| a.stmt[0] ^= 1, |a| a.proof[500] ^= 1] { let mut b = s.agg.clone(); f(&mut b); assert!(!verify_agg(&t.r, &b)); } }
    assert_eq!(f.agg.proof.len(), min_len(&t.circuit(f.agg.id).sh));
    // bad children, forced through the prover
    let up = |t: &Tower, id: usize, b: &Agg, h| { let k = t.r.node[id].as_ref().unwrap().0.k; aggregate(&t.r, id, &vec![b; k], &Hints { height: h, force: true, ..Default::default() }).is_some_and(|x| verify_agg(&t.r, &x)) };
    let bad = |id: usize, a: &Agg, h: u64| for i in 0..40 { let mut b = a.clone(); match i { 0 => b.id = if b.id == 2 { 1 } else { t.ids.lift }, 1 => b.height ^= 1, 2 => b.stmt[1] ^= 1, 3 | 4 => if let Some(x) = b.acc.iter_mut().rev().nth(7 * (i - 3)) { *x ^= 1 } else { continue }, 5 => b.height = 17, _ => { let n = b.proof.len(); b.proof[(i - 6) * (n - 1) / 33] ^= 1 } }
        if b.acc.is_empty() && b.height > 0 { continue; } assert!(!up(&t, id, &b, h), "{id} {i}"); };
    assert!(up(&t, t.ids.first[0], &l[12].agg, 1)); bad(t.ids.first[0], &Agg { id: 2, ..l[12].agg.clone() }, 1);
    for id in [&[t.ids.upper][..], &t.ids.down].concat() { let top = 8 - (wide && id == t.ids.upper) as u64; assert!(up(&t, id, &a.agg, 2) && up(&t, id, &a.agg, top) && [0, 1, top + 1, 15].iter().all(|h| !up(&t, id, &a.agg, *h))); bad(id, &a.agg, 2); }
    attack("agg.level.less", || { let u = tower(wide); let a = u.merge(0, &leaves(&u, 0, 4), |_, _| {}).unwrap(); up(&u, u.ids.upper, &a.agg, 1) });
    // heights outside a circuit's range are checked twice: inside it, and by whatever verifies it
    let at = |h: u64, parent: u64| { let u = tower(wide); let a = aggregate(&u.r, u.ids.first[0], &[&leaves(&u, 0, 1)[0].agg; 4], &Hints { height: h, force: true, ..Default::default() }).unwrap(); if parent > 0 { up(&u, u.ids.upper, &a, parent) } else { verify_agg(&u.r, &a) } };
    for (h, parent, n) in [(0, 0, "stamp.level"), (9, 0, "stamp.level"), (0, 1, "agg.level.child")] { assert!(!without(&[n], || at(h, parent)) && !without(&["agg.level.range"], || at(h, parent)) && without(&[n, "agg.level.range"], || at(h, parent)), "{n}"); }
    attack("stamp.proof", || t.verify(&a.encode(), &[X; 4])); attack("stamp.leaf.form", || { let mut e = l[0].encode(); e[1] = 3; t.verify(&e, &l[0].active()) });
    // a wallet proof of X against empty matrices, made under number id and shown under number pick
    let empty = |circuits: &[usize], id: usize, pick: &[u64]| { let nd = Node { sh: Shape { dom: 1 << 12 | 1, ..Shape::parse(config(wide).merge) }, k: 4, ch: circuits.to_vec(), lv: (1, 8) }; let sh = Shape { dom: 1 << 12, ..Shape::parse(LEAF[0]) };
        let mut r = registry(circuits.iter().map(|&i| (i, Circuit { sh: sh.clone(), ..wallet::circuit(LEAF[0], &inner2(i - 1)) })).collect(), vec![(8, nd)]); r.c[7] = Some(Circuit::empty(&sh));
        let mut n = narrow::circuit::Circuit::empty(&inner(0).sh); n.sh.dom = sh.dom; let mut c = narrow::circuit::Cx::new(narrow::circuit::Mode::Witness, &n.sh); c.id = id as u64; for i in 0..4 { let w = c.ck(X[i]); c.public(1 + i, &w); }
        let f = Agg { proof: narrow::prove::prove(&n, &r.key, c.finish().0, &[1; 4], false).unwrap(), stmt: X, id: 7, ..Default::default() };
        let a = aggregate(&r, 8, &[&f; 4], &Hints { height: 1, pick: Some(pick.to_vec()), force: true, key: None }).unwrap(); r.c[7] = None; verify_agg(&r, &a) };
    attack("agg.acc", || empty(&[1, 2], 1, &[1, 0])); attack("agg.pick.one", || empty(&[1, 2, 4], 7, &[1, 1, 1]));
    // a child whose own children were verified under another key
    attack("agg.key", || { let mut u = tower(wide); let (k, id) = (u.r.key, u.ids.first[0]); u.r.key = X; let l = leaves(&u, 0, 1); let mut c = Cx::new(Mode::Witness, &u.circuit(id).sh);
        let mut a = build(&mut c, &u.r, true, id, &[&l[0].agg; 4], &Hints { height: 1, ..Default::default() }); a.proof = force(u.circuit(id), &k, c.finish().0, None).unwrap(); u.r.key = k;
        verify_agg(&u.r, &aggregate(&u.r, u.ids.upper, &[&a; 4], &Hints { height: 2, force: true, key: Some(X), pick: None }).unwrap()) });
    // a proof against empty matrices passes the parent circuits; only the last check of the accumulated claim rejects it
    attack("stamp.decide", || { let mut u = tower(wide); let id = a.agg.id; let sh = u.circuit(id).sh.clone(); let mut b = Agg { stmt: [6; 4], ..a.agg.clone() };
        let mk = |md, x: Dg| { let mut c = Cx::new(md, &sh); c.parallel(8, 4); for i in 0..7 { let w = c.word([x[0], x[1], x[2], x[3], id as u64, 1, 0][i]); c.public(1 + i, &w); } c.finish() }; u.r.c[id] = mk(Mode::Setup, Z).1;
        let (d, p): (_, Vec<F>) = (dm(&a), b.acc.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()); let (o, n) = (d.ng + d.nb, b.acc.len()); b.acc[n - 3..].copy_from_slice(&prover::fast::Pv::at(&p[..d.ng], &p[o..o + 8], &p[d.ng..o]).all(&u.r.c, &p[o + 8..o + 13 + d.ib]).val().0);
        let x = hchain("agg", D_AGG, &[&[id as u64, 1], &u.r.key[..], &b.stmt, &b.acc].concat()); b.proof = force(u.circuit(id), &u.r.key, mk(Mode::Witness, x).0, None).unwrap();
        assert!(!verify_agg(&t.r, &b)); ok(&t, &u.finalize(&u.step(u.ids.upper, &[&Stamp { agg: b, tree: Tree::Leaf([6; 4]) }]).unwrap()).unwrap()) }); }
