use base::*; use prover::{circuit::*, field::F, prove::*}; use stamp::{recursion::*, *};
/// shapes of the wide node and of the down node
const PLAIN: [&str; 2] = ["14,106,1,0,0,1,128,7,12,10,0,4,9,5,0,4,6,4,0@12", "12,64,1,0,0,1,192,6,10,18,0,5,6,4,0@8"];
const PINNED: [&str; 2] = ["14,106,1,0,0,1,128,7,12,10,0,4,9,5,0,4,6,4,0/3,140,3@12", "13,106,1,0,0,1,128,7,12,6,0,4,9,4,0,3,7,3,0/3,140,3@8"];
#[test] fn plain() { wide(PLAIN) } #[test] fn pinned() { wide(PINNED) }
fn tower(q: [&str; 2]) -> Tower { let mut c = Config::of(Profile::SmallTest); c.wide = Some((q[0].into(), vec![4], 4)); c.down = Some(q[1].into()); c.cover = 0;
    Tower::with(vec![vec![demo_circuit(LEAF_TEST_799, 0).0, demo_circuit(LEAF_TEST_799, 1).0], vec![demo_circuit(LEAF_TEST_1471, 2).0]], c) }
fn ok(t: &Tower, s: &Stamp) -> bool { t.verify_bytes(&s.encode(), &s.active()) }
fn attack(name: &str, f: impl Fn() -> bool) { assert!(!f(), "{name}: accepted"); assert!(without(&[name], &f), "{name}: needs more"); }
fn wide(q: [&str; 2]) { let t = tower(q); let l: Vec<Stamp> = (0..23).map(|i| demo_leaf(&t, i % 3, i as u64)).collect(); let dm = |s: &Stamp| t.r.node[s.agg.id].as_ref().unwrap().1;
    let (a, m) = (t.aggregate(l.iter().step_by(3).take(4).cloned().collect()).unwrap(), t.aggregate(l.clone()).unwrap()); let dn = t.step(t.ids.down, &[&m], None).unwrap(); assert!(a.agg.id == t.ids.wl[0] && m.agg.id == t.ids.wm && m.height() == 3);
    for s in [&a, &m, &dn, &t.finalize(&m, false).unwrap(), &t.finalize(&m, true).unwrap(), &t.aggregate(vec![m.clone(), t.aggregate(vec![demo_leaf(&t, 0, 99), demo_leaf(&t, 1, 98)]).unwrap()]).unwrap()] { assert!(ok(&t, s) && decide(&t.r, dm(s), &s.agg.acc) && decide_ref(&t.r, dm(s), &s.agg.acc));
        for i in 0..s.agg.acc.len() / 3 { let mut x = s.agg.acc.clone(); x[3 * i + i % 3] ^= 2; assert!(!decide(&t.r, dm(s), &x)); }
        for f in [(|a| a.id ^= 1) as fn(&mut Agg), |a| a.height += 1, |a| a.acc[0] ^= 1, |a| a.stmt[0] ^= 1, |a| a.proof[500] ^= 1] { let mut b = s.agg.clone(); f(&mut b); assert!(!verify_agg(&t.r, &b)); } }
    // bad wide children, forced through the prover
    let hi = |h| Hints { height: h, join: vec![0; 3], force: true, ..Default::default() }; let up = |t: &Tower, id, b: &Agg, h| { let k = t.r.node[id as usize].as_ref().unwrap().0.k; aggregate(&t.r, id, &vec![b; k], &hi(h)).is_some_and(|x| verify_agg(&t.r, &x)) }; let o = t.ids.wl[1];
    for id in [t.ids.wm, t.ids.down] { assert!(up(&t, id, &a.agg, 2) && up(&t, id, &a.agg, 8) && !up(&t, id, &a.agg, 10) && !up(&t, id, &a.agg, 1) && !up(&t, id, &a.agg, 11) && !up(&t, id, &a.agg, 0));
        for i in 0..40 { let mut b = a.agg.clone(); match i { 0 => b.id = o, 1 => b.height = 0, 2 => b.stmt[1] ^= 1, 3 => b.acc[7] ^= 1, 4 => *b.acc.last_mut().unwrap() ^= 1, 5 => b.height = 17, _ => { let n = b.proof.len(); b.proof[(i - 6) * (n - 1) / 33] ^= 1 } } assert!(!up(&t, id, &b, 2), "{id} {i}"); } }
    attack("agg.level.less", || { let u = tower(q); let a = u.aggregate((0..4).map(|i| demo_leaf(&u, 0, i)).collect()).unwrap(); up(&u, u.ids.wm, &a.agg, 1) });
    // a wide proof against empty matrices passes the parent circuits; only the decision rejects it
    for top in [0, 1] { attack("stamp.decide", || { let mut u = tower(q); let id = a.agg.id; let sh = u.r.c[id].as_ref().unwrap().sh.clone(); let mut b = Agg { stmt: [6; 4], ..a.agg.clone() };
        let mk = |md, x: Dg| { let mut c = Cx::new(md, &sh); c.parallel(8, 4); for i in 0..7 { let w = c.word([x[0], x[1], x[2], x[3], id as u64, 1, 0][i]); c.public(1 + i, &w); } c.finish() }; u.r.c[id] = mk(Mode::Setup, Z).1;
        let (d, p): (_, Vec<F>) = (dm(&a), b.acc.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()); let (o, n) = (d.ng + d.nb, b.acc.len()); b.acc[n - 3..].copy_from_slice(&prover::fast::Pv::at(&p[..d.ng], &p[o..o + 8], &p[d.ng..o]).all(&u.r.c, &p[o + 8..o + 13 + d.ib]).val().0);
        let x = hk("agg", &[&[id as u64, 1], &u.r.key[..], &b.stmt, &b.acc].concat()); b.proof = prove_dbg(u.r.c[id].as_ref().unwrap(), &u.r.key, mk(Mode::Witness, x).0, &[0; 4], false, &mut Dbg::default()).unwrap();
        assert!(!verify_agg(&t.r, &b)); let mut s = u.step(u.ids.wm, &[&Stamp { agg: b, tree: Tree::Leaf([6; 4]) }], None).unwrap(); if top == 1 { s = u.step(u.ids.down, &[&s], None).unwrap(); } ok(&t, &s) }); } }
