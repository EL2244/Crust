//! The tower as specified: tweak families, levels, complete trees, covers and the registry's digest, on small insecure shapes.
use base::*;
use payment::sample::*;
use prover::{block::J_T, circuit::*, prove::*};
use stamp::{recursion::*, *};
use std::collections::BTreeSet;

fn tower() -> Tower { let c = |s, k| demo_circuit(s, k).0; Tower::new(vec![vec![c(LEAF_TEST_799, 0), c(LEAF_TEST_799, 1)], vec![c(LEAF_TEST_1471, 2)]], Profile::SmallTest) }
fn ok(t: &Tower, s: &Stamp) -> bool { t.verify_bytes(&s.encode(), &s.active()) }
fn forced(t: &Tower, id: usize, ch: &[&Agg], height: u64) -> Agg { aggregate(&t.r, id, ch, &Hints { height, force: true, ..Default::default() }).unwrap() }
fn attack(names: &[&str], f: impl Fn() -> bool) { for n in names { let rest: Vec<&str> = names.iter().copied().filter(|x| x != n).collect(); assert!(!without(&rest, &f), "{n} alone must stop it"); } assert!(without(names, &f), "{names:?}: other checks stop it too"); }

#[test] fn tweaks_follow_the_table() {
    let t = tower();
    let l = demo_leaf(&t, 0, 1);
    let a = t.step(t.ids.pl[0], &[&l], None).unwrap();
    let b = t.step(t.ids.pm, &[&a], None).unwrap();
    let sh = &t.r.c[t.ids.pm].as_ref().unwrap().sh;
    let mut c = Cx::new(Mode::Witness, sh);
    build(&mut c, &t.r, true, t.ids.pm, &[&a.agg, &b.agg], &Hints { height: 3, ..Default::default() });
    let w = c.finish().0;
    let tw: Vec<u64> = (1..w.used).map(|k| w.w[k * sh.stride() + J_T]).collect();
    let of = |f: u64| tw.iter().copied().filter(move |x| x >> 54 == f);
    assert_eq!(tw.iter().map(|x| x >> 54).collect::<BTreeSet<_>>(), [0, 4, 5, 6].into());
    // proofs: gen 0, the children's levels, their geometry, all four kinds; each transcript is numbered from 0
    let g = sh.dom & 15;
    assert_eq!(of(5).map(|x| (x >> 50 & 15, x >> 46 & 15, x >> 42 & 15, x >> 40 & 3)).collect::<BTreeSet<_>>(), (1..3).flat_map(|l| (0..4).map(move |k| (0, l, g, k))).collect());
    let calls: Vec<u64> = of(5).filter(|x| x >> 30 & 0xfff == 0 && x >> 46 & 15 == 1).map(|x| x & ((1 << 30) - 1)).collect();
    assert_eq!(calls, (0..calls.len() as u64).collect::<Vec<_>>());
    // the fold: one call per child, one for the second hints, and one per variable
    let n = t.r.node[t.ids.pm].as_ref().unwrap().1.len() as u64 - 1;
    assert_eq!(of(6).collect::<Vec<_>>(), (0..3 + n).map(|i| 6 << 54 | (t.ids.pm as u64) << 42 | i).collect::<Vec<_>>());
    // chains: only agg, with the last block flagged
    assert!(of(4).all(|x| x >> 50 & 15 == 2) && of(4).filter(|x| x >> 16 & 1 == 1).count() == 3);
}

#[test] fn one_accumulator_format_of_53_variables() {
    let p = params(Scale::S, Signing::default());
    let r = payment::proofs::Real::new(&p, &all_classes(Scale::S), Profile::Throughput).tower.r;
    assert!(r.node.iter().flatten().all(|n| n.1 == Dims { ng: 17, ib: 8, nb: 15, nl: 0 } && n.1.len() == 54 && [1, 2, 8, 16].contains(&n.0.k)));
    // every geometry below the wraps has a parent of arity at least 8 at each merge level
    let geo = |i: usize| r.c[i].as_ref().unwrap().sh.dom;
    for i in (1..256).filter(|i| r.c[*i].is_some()) { for l in (1..=8).chain(11..=12) {
        let low = r.node[i].as_ref().map_or(0, |n| n.0.lv.0);
        if low < l { assert!(r.node.iter().flatten().any(|n| n.0.k >= 8 && n.0.allows(l) && n.0.ch.contains(&i)), "geometry {} at level {l}", geo(i)); } } }
}

#[test] fn every_shape_has_a_certificate() {
    let out = include_str!("../../certificates.out");
    let c = Config::of(Profile::ThirdWrap);
    let (deep, wide) = (c.deep.unwrap(), c.wide.unwrap());
    for s in GEO_S.into_iter().chain(GEO_L).map(String::from).chain([c.pair, wide.0, c.term, deep.0, deep.1]) {
        let sh = Shape::parse(&s);
        let head = format!("nb {}, n_fin {}, ", sh.nb, sh.nfin);
        let levels: Vec<String> = sh.lv.iter().map(|l| format!("level ({}, {}, {}, {})", l.k, l.d, l.t, l.g)).collect();
        let lines: Vec<&str> = out.lines().collect();
        assert!(sh.lanes == 1 && (0..lines.len()).any(|i| lines[i].contains(&head) && levels.iter().enumerate().all(|(j, l)| lines[i + 1 + j].contains(l))), "{s}");
    }
}

#[test] fn life_cycle() {
    let t = tower();
    let l: Vec<Stamp> = (0..11).map(|i| demo_leaf(&t, i % 3, i as u64)).collect();
    let d: Vec<Dg> = l.iter().map(|s| s.agg.stmt).collect();
    let set = |v: &[Dg]| v.iter().copied().collect::<BTreeSet<_>>();
    for n in [1, 2, 3, 6, 11] {
        let a = t.aggregate(l[..n].to_vec()).unwrap();
        assert!(a.active().len() == n && set(&a.active()) == set(&d[..n]) && ok(&t, &a));
        for deep in [false, true] { let f = t.finalize(&a, deep).unwrap(); assert!(f.height() == 10 && ok(&t, &f)); }
    }
    let (a, b) = (t.aggregate(l[..5].to_vec()).unwrap(), t.aggregate(l[5..8].to_vec()).unwrap());
    let f = t.finalize(&a, false).unwrap();
    for m in 1..32u32 { let p = f.project(|x| m >> d.iter().position(|y| y == x).unwrap() & 1 == 1).unwrap(); assert!(p.active().len() == m.count_ones() as usize && ok(&t, &p)); }
    assert!(t.aggregate(vec![f.clone(), b.clone()]).is_none() && t.finalize(&f, false).is_none());
    // a spare place holds the repeated child's root, so the map can show it as active or as a cut
    let s = t.step(t.ids.wl[0], &[&l[0], &l[1], &l[3]], None).unwrap();
    assert_eq!(s.agg.stmt, tree::join(&tree::join(&d[0], &d[1]), &tree::join(&d[3], &d[3])));
    // eight merge levels, then the wrap at 9
    let mut s = a.clone();
    while let Some(n) = t.step(t.ids.wm, &[&s], None) { s = n; }
    assert!(s.height() == 8 && ok(&t, &t.finalize(&s, false).unwrap()) && t.finalize(&s, true).is_none());
    let g = t.finalize(&b, true).unwrap();
    let c = t.cover_blocks(&[vec![f.clone(), l[8].clone(), b.clone()], vec![g.clone(), s.clone()], vec![l[9].clone()]]).unwrap();
    assert!(c.height() == 14 && t.verify_cover(&c.encode(), &c.active()));
    assert_eq!(set(&c.active()), set(&[&f, &l[8], &b, &g, &s, &l[9]].map(|s| s.agg.stmt)));
    assert!(!t.verify_cover(&f.encode(), &f.active()));
    let i = &t.ids;
    assert!(t.mergeable(&[(i.wm, 7); 4]) && !t.mergeable(&[(i.wm, 7); 5]) && t.mergeable(&[(i.wm, 8)]) && !t.mergeable(&[(i.tm, 10)]) && t.mergeable(&[(1, 0); 999]));
}

#[test] fn levels_are_checked_against_the_table() {
    // a merge at level h, verified alone or under a terminal wrap at level 14
    let run = |h: u64, wrapped: bool| { let t = tower(); let l = demo_leaf(&t, 0, 1); let a = forced(&t, t.ids.pl[0], &[&l.agg; 2], h);
        verify_agg(&t.r, &if wrapped { forced(&t, t.ids.tm, &[&a], 14) } else { a }) };
    assert!(run(8, false) && run(8, true));
    for h in [9, 11, 13] { attack(&["stamp.level", "agg.level.range"], || run(h, false)); attack(&["agg.level.child", "agg.level.range"], || run(h, true)); }
    attack(&["agg.level.less"], || { let t = tower(); let l = demo_leaf(&t, 0, 1); let a = forced(&t, t.ids.pl[0], &[&l.agg; 2], 3); verify_agg(&t.r, &forced(&t, t.ids.pm, &[&a; 2], 3)) });
}

#[test] fn the_digest_covers_table_and_matrices() {
    let t = tower();
    assert_eq!(digest(&t.r), t.r.key);
    let changed = |f: &dyn Fn(&mut Registry)| { let mut r = t.r.clone(); f(&mut r); digest(&r) != t.r.key };
    let (m, w) = (t.ids.wm, t.ids.wrap);
    assert!(changed(&|r| r.node[w].as_mut().unwrap().0.levels ^= 1 << 12) && changed(&|r| r.c[m].as_mut().unwrap().sh.lv[0].g += 1));
    assert!(changed(&|r| r.c[m].as_mut().unwrap().rep[0].ent[5].1.0[2] ^= 1) && changed(&|r| r.c[1].as_mut().unwrap().top[3].ent[9].0 ^= 1));
    // another generation has other tweaks and another digest, and does not accept this one's proofs
    let c = |s, k| demo_circuit(s, k).0;
    let u = Tower::specified(vec![vec![c(LEAF_TEST_799, 0), c(LEAF_TEST_799, 1)], vec![c(LEAF_TEST_1471, 2)]], Config::of(Profile::SmallTest), 3);
    let l = demo_leaf(&u, 0, 1);
    assert!(ok(&u, &u.finalize(&l, false).unwrap()) && !ok(&t, &l));
}

const X: Dg = [6; 4];
/// A proof of X for a circuit with no constraints, made under the id and key of a wallet circuit.
fn fake(sh: &Shape, key: &Dg, slot: usize, id: u64) -> Agg {
    let mut c = Cx::new(Mode::Witness, sh);
    c.id = id;
    for i in 0..4 { let w = c.ck(X[i]); c.public(1 + i, &w); }
    Agg { proof: prove_dbg(&Circuit::empty(sh), key, c.finish().0, &[1; 4], false, &mut Dbg::default()).unwrap(), stmt: X, id: slot, ..Default::default() }
}
fn pair() -> Tree { Tree::node(Tree::Leaf(X), Tree::Leaf(X)) }
/// The table with an empty circuit under an id, as a cheating prover holds it.
fn emptied(t: &mut Tower, id: usize) -> Shape {
    let sh = t.circuit(0).sh.clone();
    t.r.c[id] = Some(Circuit { vk: t.r.key, ..Circuit::empty(&sh) });
    t.r.packed = t.r.c.iter().enumerate().filter_map(|(i, c)| Some((i, prover::packed::Packed::new(c.as_ref()?)))).collect::<Vec<_>>().into();
    sh
}

#[test] fn merges_refuse_false_children() {
    // the fold carries the false claim up, and the validator finds it, also above a wrap
    for wrapped in [false, true] { attack(&["stamp.decide"], || { let (t, mut u) = (tower(), tower()); let sh = emptied(&mut u, 1);
        let a = Stamp { agg: forced(&u, u.ids.pl[0], &[&fake(&sh, &u.r.key, 1, 1); 2], 1), tree: pair() };
        ok(&t, &if wrapped { u.finalize(&a, false).unwrap() } else { a }) }); }
    let picked = |pick: Vec<u64>, slot: usize, id: u64, groups: Vec<Vec<Circuit>>| { let c = Config::of(Profile::SmallTest); let (t, mut u) = (Tower::specified(groups.clone(), c.clone(), 0), Tower::specified(groups, c, 0));
        let sh = emptied(&mut u, slot);
        u.r.packed = t.r.packed.clone();
        let a = aggregate(&u.r, u.ids.pl[0], &[&fake(&sh, &u.r.key, slot, id); 2], &Hints { height: 1, force: true, pick: Some(pick), ..Default::default() }).unwrap();
        ok(&t, &Stamp { agg: a, tree: pair() }) };
    let c = |k| demo_circuit(LEAF_TEST_799, k).0;
    attack(&["agg.acc"], || picked(vec![1, 0], 200, 1, vec![vec![c(0), c(1)]]));
    // a child under another digest of the registry
    attack(&["agg.key"], || { let mut t = tower(); let k = t.r.key; t.r.key = X; t.r.c[1].as_mut().unwrap().vk = X; let l = demo_leaf(&t, 0, 1);
        let ci = t.r.c[t.ids.pl[0]].clone().unwrap(); let mut c = Cx::new(Mode::Witness, &ci.sh);
        let mut a = build(&mut c, &t.r, true, t.ids.pl[0], &[&l.agg; 2], &Hints { height: 1, ..Default::default() });
        a.proof = prove_dbg(&ci, &k, c.finish().0, &Z, false, &mut Dbg::default()).unwrap(); t.r.key = k;
        verify_agg(&t.r, &aggregate(&t.r, t.ids.pm, &[&a; 2], &Hints { height: 2, force: true, key: Some(X), ..Default::default() }).unwrap()) });
}

/// Selectors that name an id outside the merge's list: all three of 1, 2 and 4 give 7, where M is empty, and none gives 0.
#[test] fn a_child_is_one_of_the_list() {
    let run = |pick: Vec<u64>, id: u64| {
        let geometry = |s: &str, g: u64| Shape { dom: 1 << 12 | g, ..Shape::parse(s) };
        let c = |k| Circuit { sh: geometry(LEAF_TEST_799, 0), ..demo_circuit(LEAF_TEST_799, k).0 };
        let nd = Node { app: None, sh: geometry(&Config::of(Profile::SmallTest).term, 1), k: 1, ch: vec![1, 2, 4], ib: 8, trims: 0, toll: false, lv: (1, 8), levels: 0x1fe };
        let mut r = registry(vec![(1, c(0)), (2, c(1)), (4, c(3))], vec![(8, nd)]);
        let (sh, key) = (c(0).sh, r.key);
        r.c[7] = Some(Circuit::empty(&sh));
        let a = aggregate(&r, 8, &[&fake(&sh, &key, 7, id)], &Hints { height: 1, force: true, pick: Some(pick), ..Default::default() }).unwrap();
        r.c[7] = None;
        verify_agg(&r, &a) };
    attack(&["agg.pick.one"], || run(vec![1; 3], 7));
    assert!(!run(vec![0; 3], 0));
}

#[test] fn validators_check_the_map() {
    let t = tower();
    let l: Vec<Stamp> = (0..4).map(|i| demo_leaf(&t, 0, i)).collect();
    let a = t.finalize(&t.aggregate(l.clone()).unwrap(), false).unwrap();
    let (d, e) = (a.active(), a.encode());
    attack(&["stamp.active"], || t.verify_bytes(&e, &[&d[..], &[X]].concat()));
    attack(&["map.active"], || t.map(&e, &[&d[..], &[X]].concat()).is_some());
    attack(&["stamp.root"], || t.verify(&Stamp { agg: a.agg.clone(), tree: Tree::Leaf(X) }, &[X]));
    attack(&["stamp.proof"], || t.verify_bytes(&e, &[X; 4]));
    attack(&["stamp.proof"], || t.verify_bytes(&l[0].encode(), &[X]));
    attack(&["stamp.leaf.form"], || { let mut e = l[0].encode(); e[1] = 3; t.verify_bytes(&e, &d[..1]) });
    attack(&["tree.reencode"], || { let mut e = e.clone(); e[2] |= 0x80; t.verify_bytes(&e, &d) });
    attack(&["tree.canonical"], || { let n = |a, b| Tree::Node(Box::new(a), Box::new(b));
        t.verify_bytes(&Stamp { agg: a.agg.clone(), tree: n(n(Tree::Cut(d[0]), Tree::Cut(d[1])), n(Tree::Leaf(d[2]), Tree::Leaf(d[3]))) }.encode(), &d[2..]) });
    attack(&["cover.level"], || t.verify_cover(&e, &d));
    // the same proof under another level, id or accumulator
    for (at, bit) in [(1, 4), (0, 1), (4, 1), (4 + 24 * 30, 1)] { let mut x = e.clone(); x[at] ^= bit; assert!(!t.verify_bytes(&x, &d)); }
    for n in [0, 1, 2, 100, e.len() - 8, e.len() - 1] { assert!(!t.verify_bytes(&e[..n], &d)); }
    assert!(!t.verify_bytes(&[&e[..], &[0; 8]].concat(), &d));
}

#[test] fn packed_matrices_give_the_same_values() {
    let (t, mut r) = (tower(), Rng::new(5));
    let mut plain = t.r.clone();
    plain.packed = Default::default();
    let a = t.aggregate((0..6).map(|i| demo_leaf(&t, i % 3, i as u64)).collect()).unwrap().agg;
    let d = t.r.node[a.id].as_ref().unwrap().1;
    assert!(decide(&t.r, d, &a.acc) && decide(&plain, d, &a.acc));
    for _ in 0..20 { let mut x = a.acc.clone(); let i = r.below(x.len() as u64) as usize; x[i] ^= 1; assert!(!decide(&t.r, d, &x) && !decide(&plain, d, &x)); }
}

#[test] fn ledger_tweaks_follow_the_table() {
    let t = |sub: u64, level: u64| 3 << 54 | sub << 50 | level;
    assert_eq!([app(D_FOREST, 9), app(D_TILE, 0), app(D_TILE, 2), app(D_COV, 6), app(D_DIR, 1), app(D_STREAM, 0)], [t(0, 9), t(1, 0), t(2, 2), t(3, 6), t(4, 1), t(5, 0)]);
    assert_eq!([D_E, D_STMT, D_AGG].map(|d| chain_tweak(d, true, 7)), [0, 1, 2].map(|d| 4 << 54 | d << 50 | 1 << 16 | 7));
    assert_eq!(payment::ledger::no_keys(), ([hk("empty", &[]); 5], 0));
    // the prover's randomness is made of 32-byte outputs in family 9
    let (s, h) = (prover::pcs::salts(&X, 3), |t: u64| prover::hash::h(9 << 54 | t, &X, &[0; 8]));
    assert_eq!(s[..], [h(3), h(1 << 49 | 3)].concat());
}
