use base::*; use prover::{circuit::*, prove::*}; use stamp::{recursion::*, tree::*, *};
fn cfg(extra: bool) -> Config { let mut c = Config::of(Profile::SmallTest); if extra { c.trims = 4; c.toll = true; } c }
fn tower(extra: bool) -> Tower { let c = |s, k| demo_circuit(s, k).0; Tower::with(vec![vec![c(LEAF_TEST_799, 0), c(LEAF_TEST_799, 1)], vec![c(LEAF_TEST_1471, 2)]], cfg(extra)) }
fn ok(t: &Tower, s: &Stamp) -> bool { let a = s.active(); let (x, y) = (t.verify(s, &a), t.verify_bytes(&s.encode(), &a)); assert_eq!(x, y); x }
/// the attack fails, and passes once the check is deleted
fn attack(name: &str, f: impl Fn() -> bool) { assert!(!f(), "{name}: attack accepted"); assert!(without(&[name], &f), "{name}: attack needs more than this check"); }
const X: Dg = [6, 6, 6, 6];
fn hints(h: u64, join: &[u64]) -> Hints { Hints { height: h, join: join.to_vec(), force: true, ..Default::default() } }
/// proof of X for a circuit with no glue constraints, under any key
fn fake(sh: &Shape, key: &Dg, id: usize) -> Agg { let mut c = Cx::new(Mode::Witness, sh); c.id = id as u64 % 14; for i in 0..4 { let w = c.ck(X[i]); c.public(1 + i, &w); }
    Agg { proof: prove_dbg(&Circuit::empty(sh), key, c.finish().0, &[1; 4], false, &mut Dbg::default()).unwrap(), stmt: X, id, ..Default::default() } }
#[test] fn life_cycle() { let t = tower(false); let l: Vec<Stamp> = (0..11).map(|i| demo_leaf(&t, i % 3, i as u64)).collect(); let d: Vec<Dg> = l.iter().map(|s| s.agg.stmt).collect(); assert!(l.iter().all(|s| ok(&t, s)));
    for n in [1, 2, 3, 6, 11] { let a = t.aggregate(l[..n].to_vec()).unwrap(); let mut x = a.active(); x.sort(); let mut y = d[..n].to_vec(); y.sort(); assert_eq!(x, y); assert_eq!(a.tree.cuts(), 0); assert!(ok(&t, &a)); assert!(ok(&t, &t.finalize(&a, false).unwrap())); }
    let (a, b) = (t.aggregate(l[..5].to_vec()).unwrap(), t.aggregate(l[3..8].to_vec()).unwrap()); let f = t.finalize(&a, false).unwrap();
    for m in 1..32u32 { let keep = |x: &Dg| m >> d.iter().position(|y| y == x).unwrap() & 1 == 1; let p = f.project(keep).unwrap(); assert_eq!(p.active().len(), m.count_ones() as usize); assert!(ok(&t, &p)); assert_eq!(t.count(&p.encode()), Some(p.active().len())); }
    assert!(f.project(|_| false).is_none());
    let c = cover(&[a.clone(), b.clone()], |x| *x != d[0]); assert_eq!(c.iter().map(|s| s.active().len()).sum::<usize>(), 7);
    let m = t.aggregate([c, vec![l[9].clone()]].concat()).unwrap(); assert!(ok(&t, &m) && m.active().len() == 8);
    assert!(t.aggregate(vec![f.clone(), b.clone()]).is_none() && t.finalize(&f, false).is_none());
    let g = t.finalize(&b, true).unwrap(); let v = [f.clone(), t.finalize(&l[10], false).unwrap(), g.project(|x| !f.active().contains(x)).unwrap()]; assert!(f.height() == 10 && g.height() == 10 && ok(&t, &g));
    let c = t.cover_range(&v).unwrap(); assert!(ok(&t, &c) && c.height() == 14 && c.active() == v.iter().flat_map(|s| s.active()).collect::<Vec<_>>() && t.cover_range(&[b.clone()]).is_none());
    let i = &t.ids; assert!(t.mergeable(&[(i.pm, 6); 4]) && !t.mergeable(&[(i.pm, 6); 5]) && t.mergeable(&[(i.wm, 6); 4]) && !t.mergeable(&[(i.wm, 8)]) && !t.mergeable(&[(i.tm, 10)]) && t.mergeable(&[(1, 0); 999]));
    assert!(t.mergeable(&[(i.wm, 2), (i.wm, 2), (i.wm, 6), (i.wm, 6), (i.wm, 6)]));
    let c = t.cover_blocks(&[vec![f.clone(), l[8].clone(), b.clone()], vec![g.clone()], vec![l[9].clone()]]).unwrap(); let mut x = c.active(); assert!(t.verify_cover(&c.encode(), &x)); x.sort(); let mut y = [&f, &l[8], &b, &g, &l[9]].map(|s| s.agg.stmt); y.sort(); assert_eq!(x, y);
    attack("cover.level", || t.verify_cover(&f.encode(), &f.active()));
    let mut bad = l[1].clone(); bad.agg.proof[99] ^= 1; assert!(t.aggregate(vec![l[0].clone(), bad]).is_none());
    let mut s = t.aggregate(l[..2].to_vec()).unwrap(); while let Some(n) = t.step(t.ids.pm, &[&s], None) { s = n; } assert!(s.height() == 8 && ok(&t, &s));
    let (e, act) = (f.project(|x| *x != d[1]).unwrap().encode(), f.project(|x| *x != d[1]).unwrap().active()); let mut r = Rng::new(1);
    for i in (0..80).chain((0..200).map(|_| r.below(e.len() as u64) as usize)) { let mut x = e.clone(); x[i] ^= 1 << (i % 8); assert!(!t.verify_bytes(&x, &act), "{i}"); }
    for n in [0, 1, 2, 3, 40, e.len() - 8] { assert!(!t.verify_bytes(&e[..n], &act)); } assert!(!t.verify_bytes(&[&e[..], &[0; 8]].concat(), &act)); }
#[test] fn native_checks() { let t = tower(false); let l: Vec<Stamp> = (0..4).map(|i| demo_leaf(&t, 0, i)).collect(); let a = t.aggregate(l.clone()).unwrap(); let d = a.active();
    attack("stamp.active", || t.verify_bytes(&a.encode(), &[&d[..], &[X]].concat()));
    attack("stamp.root", || t.verify(&Stamp { agg: a.agg.clone(), tree: Tree::Leaf(X) }, &[X]));
    attack("stamp.proof", || t.verify_bytes(&a.encode(), &[X; 4])); attack("stamp.proof", || t.verify_bytes(&l[0].encode(), &[X]));
    attack("stamp.leaf.form", || { let mut e = l[0].encode(); e[1] = 3; t.verify_bytes(&e, &d[..1]) });
    attack("tree.reencode", || t.verify_bytes(&[&a.encode()[..2], &[0b101, 1], &a.encode()[4..]].concat(), &d));
    attack("tree.reencode", || { let mut e = a.encode(); e[2] |= 0x80; t.verify_bytes(&e, &d) });
    attack("tree.canonical", || { let n = |a, b| Tree::Node(Box::new(a), Box::new(b)); let s = Stamp { agg: a.agg.clone(), tree: n(n(Tree::Cut(d[0]), Tree::Cut(d[1])), n(Tree::Leaf(d[2]), Tree::Leaf(d[3]))) }; t.verify_bytes(&s.encode(), &d[2..]) });
    attack("tree.depth", || { let mut x = Tree::Leaf(X); for _ in 0..200 { x = Tree::node(x, Tree::Leaf(X)); } Tree::decode(&x.encode(), &mut |_| Some(X)).is_some() });
    attack("stamp.decide", || { let mut u = tower(false); let (sh, vk) = (u.circuit(0).sh.clone(), u.circuit(0).vk); u.r.c[1] = Some(Circuit { vk, ..Circuit::empty(&sh) }); let f = fake(&sh, &vk, 1);
        t.verify(&Stamp { agg: aggregate(&u.r, u.ids.pl[0], &[&f; 2], &hints(1, &[0])).unwrap(), tree: Tree::Leaf(X) }, &[X]) });
    // an inner node is not a statement, a leaf is not a node
    let Tree::Node(x, _) = &a.tree else { panic!() }; assert!(!d.contains(&x.root()));
    // a leaf relation that can output a node digest is still not accepted bare
    let sh = Shape::parse(LEAF_TEST_799); let any = |m, v: Dg| { let mut c = Cx::new(m, &sh); c.id = 1; let w = c.digest(&v); for i in 0..4 { c.public(1 + i, &w[i]); } c.finish() }; let u = Tower::with(vec![vec![any(Mode::Setup, Z).1.unwrap()]], cfg(false));
    let r = join(&X, &X); let p = prove(u.circuit(0), &u.circuit(0).vk, any(Mode::Witness, r).0, &[1; 4], false).unwrap();
    attack("stamp.leaf.bare", || u.verify(&Stamp { agg: u.leaf(0, r, p.clone()).agg, tree: Tree::node(Tree::Leaf(X), Tree::Leaf(X)) }, &[X, X]));
    let q = Toll { cm: X, rate: 1, level: 1 }; let r = toll(&q, &X); let s = u.finalize(&u.leaf(0, r, prove(u.circuit(0), &u.circuit(0).vk, any(Mode::Witness, r).0, &[1; 4], false).unwrap()), false).unwrap();
    attack("stamp.toll.levels", || u.verify(&Stamp { agg: s.agg.clone(), tree: Tree::toll(q, Tree::Leaf(X)) }, &[X])); }
#[test] fn unused_public_words() { let t = tower(false); let ci = t.circuit(0); for i in 5..8 { let mut c = Cx::new(Mode::Witness, &ci.sh); demo(&mut c, 0, 799, 1); let w = c.ck(3); c.public(i, &w); let w = c.finish().0; let x = w.x;
    let p = prove_dbg(ci, &ci.vk, w, &[1; 4], false, &mut Dbg::default()).unwrap(); let s = t.leaf(0, x[1..5].try_into().unwrap(), p); assert!(!ok(&t, &s));
    assert!(!verify_agg(&t.r, &aggregate(&t.r, t.ids.pl[0], &[&s.agg; 2], &hints(1, &[0])).unwrap())); } }
#[test] fn circuit_checks() {
    attack("agg.join.bit", || { let t = tower(false); let l = demo_leaf(&t, 0, 1); verify_agg(&t.r, &aggregate(&t.r, t.ids.pl[0], &[&l.agg; 2], &hints(1, &[5])).unwrap()) });
    let lv = |h: u64, up: u64| { let t = tower(false); let l = demo_leaf(&t, 0, 1); let a = aggregate(&t.r, t.ids.pl[0], &[&l.agg; 2], &hints(h, &[0])).unwrap(); verify_agg(&t.r, &if up == 0 { a } else { aggregate(&t.r, t.ids.pm, &[&a; 2], &hints(up, &[0])).unwrap() }) };
    attack("agg.level.less", || lv(1, 1));
    // the own-level range is checked twice: inside the node and by whoever verifies it
    for (h, up, n) in [(0, 0, "stamp.level"), (9, 0, "stamp.level"), (0, 1, "agg.level.child")] { assert!(!without(&[n], || lv(h, up)) && !without(&["agg.level.range"], || lv(h, up)) && without(&[n, "agg.level.range"], || lv(h, up))); }
    attack("agg.acc", || { let mut t = tower(false); let (sh, vk) = (t.circuit(0).sh.clone(), t.circuit(0).vk); t.r.c[15] = Some(Circuit::empty(&sh)); let f = fake(&sh, &vk, 15);
        let a = aggregate(&t.r, t.ids.pl[0], &[&f; 2], &Hints { pick: Some(vec![1, 0]), ..hints(1, &[0]) }).unwrap(); t.r.c[15] = None; t.verify(&Stamp { agg: a, tree: Tree::Leaf(X) }, &[X]) });
    { let t = tower(false); let l = demo_leaf(&t, 0, 1); let mut c = Cx::new(Mode::Witness, &t.r.c[t.ids.pl[0]].as_ref().unwrap().sh); failed();
        build(&mut c, &t.r, true, t.ids.pl[0], &[&l.agg; 2], &Hints { pick: Some(vec![0, 0]), ..hints(1, &[0]) }); assert!(failed().contains(&"agg.pick.some")); }
    attack("agg.pick.one", || { let c = |k| demo_circuit(LEAF_TEST_799, k).0; let nd = Node { x: None, u: None, sh: Shape::parse(&cfg(false).term), k: 1, ch: vec![1, 2, 4], ib: 3, trims: 0, toll: false, lv: (1, 8) };
        let mut r = registry(vec![(1, c(0)), (2, c(1)), (4, c(3))], vec![(8, nd)]); let sh = c(0).sh; let vk = r.key; r.c[7] = Some(Circuit::empty(&sh));
        let a = aggregate(&r, 8, &[&fake(&sh, &vk, 7)], &Hints { pick: Some(vec![1; 3]), ..hints(1, &[]) }).unwrap(); r.c[7] = None; verify_agg(&r, &a) });
    let t = tower(false); let l = demo_leaf(&t, 0, 1); assert!(!verify_agg(&t.r, &aggregate(&t.r, t.ids.pl[0], &[&l.agg; 2], &Hints { pick: Some(vec![0, 1]), ..hints(1, &[0]) }).unwrap())); }
#[test] fn levels_are_separated() { let t = tower(false); let l = demo_leaf(&t, 0, 1); let a = t.step(t.ids.pl[0], &[&l], None).unwrap(); let b = t.step(t.ids.pm, &[&a], None).unwrap();
    let sh = &t.r.c[t.ids.pm].as_ref().unwrap().sh; let mut c = Cx::new(Mode::Witness, sh); build(&mut c, &t.r, true, t.ids.pm, &[&a.agg, &b.agg], &hints(3, &[1])); let w = c.finish().0; let mut s = std::collections::BTreeSet::new();
    // keyed-data mode: no two calls for proofs or the fold share a tweak, and each names the level of its child
    if KEYED { let id = t.ids.pm as u64; let t: Vec<u64> = (1..w.used).map(|k| w.w[k * sh.stride() + prover::block::J_T]).filter(|t| [5, 6].contains(&(t >> 54))).collect(); assert_eq!(t.iter().collect::<std::collections::HashSet<_>>().len(), t.len());
        s.extend(t.iter().map(|t| if t >> 54 == 5 { (t >> 40 & 3, t >> 46 & 15) } else { (6, t >> 42 & 255) })); return assert_eq!(s.into_iter().collect::<Vec<_>>(), [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2), (6, id)]); }
    // a chunk start or parent runs under a fixed key of a lower level, the fold or a domain; any other block continues an unfinished chunk
    // the key of "st" also covers the joins of the statement tree, since kdom maps their domain "sn" to "st"
    use prover::{block::*, hash::*}; let mut m = std::collections::HashMap::new(); m.insert(ctxkey(), (9, 0)); m.insert(kdom("st"), (8, 0)); m.insert(kdom("agg"), (8, 1));
    for i in 0..256 { for lv in 0..16 { for (j, k) in keys(tweak(T_TR, GEN, 0, sh.sid() | lv << 28)).iter().enumerate() { m.insert(kx(k, i), (j as u64, lv)); } } m.insert(kx(&keys(tweak(T_ACC, GEN, 0, (t.ids.pm as u64) << 32))[1], i), (6, 0)); }
    let g = |k: usize, j: usize| -> Dg { w.w[k * sh.stride() + j..][..4].try_into().unwrap() }; let fl = |k: usize| w.w[k * sh.stride() + J_LF] >> 32 & 255; let open: std::collections::HashSet<Dg> = (1..w.used).filter(|k| [16, 17].contains(&fl(*k))).map(|k| g(k, J_OUT)).collect();
    for k in (1..w.used).filter(|k| fl(*k) > 0) { assert!([16, 17, 18, 19, 20, 26, 27, 28, 75].contains(&fl(k)) && w.w[k * sh.stride() + J_T] < 1024); if fl(k) & 5 > 0 { s.insert(m[&g(k, J_K)]); } else { assert!(open.contains(&g(k, J_K))); } }
    assert_eq!(s.into_iter().collect::<Vec<_>>(), [(0, 1), (0, 2), (1, 1), (1, 2), (6, 0), (8, 0), (8, 1), (9, 0)]); }
#[test] fn tolls_and_trims() { let t = tower(true); let l: Vec<Stamp> = (0..7).map(|i| demo_leaf(&t, i % 2, i as u64)).collect(); let d: Vec<Dg> = l.iter().map(|s| s.agg.stmt).collect();
    let a = t.aggregate_toll(l[..4].to_vec(), Some((X, 7))).unwrap(); let b = t.aggregate_toll([&[a][..], &l[4..]].concat(), Some((Z, 9))).unwrap(); assert!(ok(&t, &b) && b.tree.tolls().len() == 2);
    let p = b.project(|x| ![d[0], d[2], d[5]].contains(x)).unwrap(); let q = t.trim(&p).unwrap(); assert!(ok(&t, &q) && p.tree.cuts() == 3 && q.tree.cuts() == 0 && q.active() == p.active() && q.tree.tolls() == p.tree.tolls());
    let Tree::Toll(_, x) = &b.tree else { panic!() }; assert!(!t.verify_bytes(&Stamp { agg: b.agg.clone(), tree: (**x).clone() }.encode(), &b.active()));
    // three leaves ((0, 1), 0); f edits the honest trim of leaf 1 and names the tree it wants
    let run = |f: &dyn Fn(&mut Hints, [Dg; 2]) -> Option<Tree>| { let t = tower(true); let l = [demo_leaf(&t, 0, 1), demo_leaf(&t, 0, 2)]; let d = [l[0].agg.stmt, l[1].agg.stmt];
        let s = t.step(t.ids.pm, &[&t.step(t.ids.pl[0], &[&l[0], &l[1]], None).unwrap(), &t.step(t.ids.pl[0], &[&l[0]], None).unwrap()], None).unwrap();
        let mut h = hints(3, &[]); h.trims = vec![s.project(|x| *x == d[0]).unwrap().tree.trim_one(9).unwrap().1]; let tr = f(&mut h, d); let agg = aggregate(&t.r, t.ids.trim, &[&s.agg], &h).unwrap();
        match tr { Some(tree) => ok(&t, &Stamp { agg, tree }), None => verify_agg(&t.r, &agg) } };
    let cat = |a: Dg, b: Dg| -> [u64; 8] { [a, b].concat().try_into().unwrap() }; use Tree::{Cut, Leaf};
    assert!(run(&|_, d| Some(Tree::node(Leaf(d[0]), Leaf(d[0])))));
    attack("trim.root", || run(&|h, d| { h.trims[0].a = X; Some(Tree::node(Leaf(X), Leaf(d[0]))) }));
    attack("trim.sibling", || run(&|h, d| { h.trims[0].path[0].raw = Some([cat(join(&d[0], &d[1]), d[0]), cat(d[0], X)]); Some(Tree::node(Leaf(d[0]), Leaf(X))) }));
    attack("trim.side.bit", || run(&|h, d| { let s = &mut h.trims[0].path[0]; s.right = prover::field::kmul(12, prover::field::kinv(60)); s.raw = Some([cat(join(&d[0], &d[1]), d[0]), cat(X, X)]); Some(Tree::node(Leaf(X), Cut(X))) }));
    attack("trim.keep.bit", || run(&|h, _| { h.trims[0].right = 5; None }));
    attack("trim.on.bit", || run(&|h, _| { h.trims[0].on = 5; None })); attack("agg.toll.bit", || run(&|h, _| { h.toll_on = 5; None }));
    // a malformed step in an idle trim
    let idle = |s: Step| run(&|h, _| { h.trims.push(Trim { path: vec![s.clone()], ..Default::default() }); None }); let ks = Step { key: kdom("sn"), ..Default::default() }; assert!(idle(ks.clone()));
    attack("trim.step.bit", || idle(Step { on: 5, ..ks.clone() })); attack("trim.toll.bit", || idle(Step { toll: 5, ..ks.clone() })); attack("trim.toll.side", || idle(Step { toll: 1, right: 1, ..ks.clone() })); attack("trim.key", || idle(Step { key: X, ..ks.clone() })); }
#[test] fn cut_bytes() { let mut v: Vec<Tree> = (0..1024).map(|i| Tree::Leaf([i, 0, 0, 0])).collect(); while v.len() > 1 { v = v.chunks(2).map(|p| Tree::node(p[0].clone(), p[1].clone())).collect(); } let mut r = Rng::new(3);
    for k in [0, 10, 100, 512, 924, 1014] { let mut p: Vec<u64> = (0..1024).collect(); for i in 0..k { let j = i + r.below(1024 - i as u64) as usize; p.swap(i, j); }
        let (a, b) = (v[0].project(&mut |d| !p[..k].contains(&d[0])), v[0].project(&mut |d| d[0] >= k as u64)); assert!(a.root() == v[0].root() && a.cuts() <= k && Tree::count_cuts(&a.encode()) == Some(a.cuts())); println!("drop {k}: random {} B, prefix {} B", a.encode().len(), b.encode().len()); } }
#[test] fn key_length_and_map_checks() {
    attack("agg.key", || { let mut t = tower(false); let k = t.r.key; t.r.key = X; t.r.c[1].as_mut().unwrap().vk = X; let l = demo_leaf(&t, 0, 1); let ci = t.r.c[t.ids.pl[0]].clone().unwrap(); let mut c = Cx::new(Mode::Witness, &ci.sh);
        let mut a = build(&mut c, &t.r, true, t.ids.pl[0], &[&l.agg; 2], &hints(1, &[0])); a.proof = prove_dbg(&ci, &k, c.finish().0, &Z, false, &mut Dbg::default()).unwrap(); t.r.key = k;
        verify_agg(&t.r, &aggregate(&t.r, t.ids.pm, &[&a; 2], &Hints { key: Some(X), ..hints(2, &[0]) }).unwrap()) });
    let t = tower(false); let l = (0..2500).map(|s| demo_leaf(&t, 0, s)).find(|l| l.encode().ends_with(&[0])).unwrap(); let e = l.encode(); attack("stamp.length", || t.verify_bytes(&e[..e.len() - 1], &l.active()));
    attack("map.active", || t.map(&e, &[l.agg.stmt, X]).is_some()); assert!(t.decode(&[1, 0, 0], &[X]).is_none() && t.count(&[1, 0, 3, 20]).is_none());
    assert!(demo_leaf(&t, 0, 1).agg.proof != demo_leaf(&t, 0, 1).agg.proof, "a repeated seed still gives fresh coins");
    assert!(!ok(&tower(true), &l), "a leaf proof does not outlive its registry");
    let u = Tower::new((0..3).map(|g| (0..8).map(|k| demo_circuit(LEAF_TEST_799, 8 * g + k).0).collect()).collect(), Profile::SmallTest); let l = demo_leaf(&u, 23, 1); let c = u.cover_blocks(&[vec![l]]).unwrap(); assert!(u.ids.ct < 256 && u.verify_cover(&c.encode(), &c.active())); }
#[test] fn native_level_range() { let t = tower(false); let l = demo_leaf(&t, 0, 1); let s = l.agg.stmt; let v = |h| prover::verify::verify(t.circuit(0), &[1, s[0], s[1], s[2], s[3], 1, h, 0], &l.agg.proof).0; assert!(v(0) && !v(16) && !v(1 << 36)); }
