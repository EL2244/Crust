//! Real cells, real 132-bit proofs, full-size constants, one shard (c = 0).
use base::*; use cell::{kit::*, objects::*, proofs::*, relation::*, tx::*}; use rayon::prelude::*; use stamp::{recursion::*, *}; use exclusion::{Holder, Par, State}; use exclusion_proofs::*;
#[test] fn chain() {
    let p = Params::new(1, false); let mut r = Real::new(&p, "ap", SHAPE_SMALL, Profile::Pair); r.t = Tower::new_x(vec![vec![setup(&p, &r.sg, &prover::circuit::Shape::parse(SHAPE_SMALL)).0]], Profile::Throughput, Some(0)); let (r, t) = (&r, &r.t);
    let mut w = World::new(r, Qt { st: State::new(Par { prune_from: 100, ..Par::full(0) }, 0), open: None }, 1); let a = Acct::new(&r.sg, 1, 1, 1); let n = w.mint(&vec![(&a, 1_000_000); 150]); let mut ho = Holder::new();
    let pay = |w: &mut World<Qt>, v: &[Held]| -> (Vec<Tx>, Vec<Stamp>) { let (t, x): (Vec<_>, Vec<_>) = v.iter().map(|h| { let mut d = w.draft(X::default(), &[(&a, Some(*h), &a, 500_000), (&a, None, &a, 500_000)]); let x = w.make(&mut d, &[(0, 1, vec![(&a, vec![0])])]).pop().unwrap(); (d.tx, x) }).unzip(); (t, x.par_iter().map(|x| r.dec(&r.prove(x, &[1; 4]).unwrap()).unwrap()).collect()) };
    let seal = |v: Vec<Stamp>| st(&t.finalize(&t.aggregate(v).unwrap(), false).unwrap()); let mine = |w: &mut World<Qt>, x: &[Tx], m: Vec<Vec<u8>>, q: Vec<Vec<u8>>, i: &[exclusion::Item], s: &[St]| { let b = assemble(&w.c, r, x, m, q, i, s)?; w.c.apply(r, &b) };
    // plain cells, before any update
    let (x, s) = pay(&mut w, &n[..136]); w.mine(vec![], &x, &[seal(s)]).unwrap(); w.skip(126); assert!(ho.update(&w.c.xb.st, 0, 256).is_none()); w.skip(1);
    let (it, u) = ho.update(&w.c.xb.st, 0, 256).unwrap(); let us = t.update(0, &[u.clone()]).unwrap(); let (x, s) = pay(&mut w, &n[136..140]); let both = seal([s, vec![us.clone()]].concat()); let e = || vec![vec![]; 4];
    assert_eq!(mine(&mut w, &[], vec![], vec![], &[exclusion::Item { rt2: u.run[255], ..it.clone() }], &[both.clone()]), Err("stamps.covered"));
    // the update leaf cut away, then alone, then posing as a cell
    let tip = w.c.tip(); mine(&mut w, &x, e(), e(), &[], &[both.clone()]).unwrap(); w.c.rewind(tip); mine(&mut w, &[], vec![], vec![], &[it.clone()], &[both.clone()]).unwrap(); w.c.rewind(tip);
    let mut b = assemble(&w.c, r, &x[..1], vec![vec![]], vec![vec![]], &[], &[]).unwrap(); b.stamps = vec![(vec![0], r.cut(&both, &mut |d| *d == u.digest(0)).unwrap().bytes)]; w.c.finish(r, &mut b); assert_eq!(w.c.apply(r, &b), Err("stamps.verify"));
    mine(&mut w, &x, e(), e(), &[it], &[both]).unwrap();
    for f in [(|a| a.id ^= 1) as fn(&mut Agg), |a| a.height = 2, |a| a.acc[0] ^= 1, |a| a.stmt[0] ^= 1] { let mut b = us.agg.clone(); f(&mut b); assert!(!verify_agg(&t.r, &b)); }
    let mut bu = u.clone(); bu.paths[7] = bu.paths[8].clone(); assert!(!aggregate(&t.r, t.ids.u[0], &[], &Hints { upd: vec![bu], force: true, ..Default::default() }).is_some_and(|a| verify_agg(&t.r, &a)));
    // respend inside the window (old root Z still named), then after pruning
    let (y, s) = pay(&mut w, &n[..1]); assert_eq!(mine(&mut w, &y, vec![vec![]], vec![vec![]], &[], &[st(&s[0])]), Err("file.new")); w.skip(72); assert_eq!(w.c.xb.st.set.len(), 24);
    let (y, s) = pay(&mut w, &n[..1]); let (h, nf) = (w.c.anchor().unwrap().h, y[0].cells[0].nf); let f = |w: &World<Qt>, nf, e| evidence(&w.c.xb.st, &ho, h, nf, e).unwrap(); let one = |s: &Stamp, f: Cleared| t.finalize(&s.clone().with_paths(f), false);
    assert_eq!(mine(&mut w, &y, vec![vec![]], vec![vec![]], &[], &[st(&s[0])]), Err("clear.evidence")); let q = f(&w, &nf, 0).1; assert_eq!(mine(&mut w, &y, vec![vec![]], vec![q], &[], &[st(&s[0])]), Err("clear.raw")); assert!(one(&s[0], f(&w, &nf, 3).0).is_none());
    let half = st(&one(&s[0], f(&w, &nf, 2).0).unwrap()); assert_eq!(mine(&mut w, &y, vec![vec![2]], vec![vec![]], &[], &[half.clone()]), Err("clear.evidence")); assert_eq!(mine(&mut w, &y, vec![vec![3]], vec![vec![]], &[], &[half.clone()]), Err("stamps.covered"));
    let none = st(&one(&s[0], f(&w, &nf, 0).0).unwrap()); let tip = w.c.tip(); for (n, m, s) in [("clear.evidence", 2, &half), ("clear.tie", 3, &none), ("clear.kind", 3, &st(&s[0]))] { assert!(mine(&mut w, &y, vec![vec![m]], vec![vec![]], &[], &[s.clone()]).is_err()); without(&[n], || mine(&mut w, &y, vec![vec![m]], vec![vec![]], &[], &[s.clone()])).unwrap(); w.c.rewind(tip); }
    for id in [t.ids.wl[0], t.ids.pl[0], t.ids.tl[0]] { let (nd, c) = (&t.r.node[id].as_ref().unwrap().0, s[0].clone().with_paths(f(&w, &nf, 3).0)); assert!(!aggregate(&t.r, id, &vec![&c.agg; nd.k], &Hints { height: nd.lv.0, force: true, ..Default::default() }).is_some_and(|a| verify_agg(&t.r, &a))); }
    // honest: all five forms in one sealed block, a cut, a reorganisation, and the last allowed height
    let (y, s) = pay(&mut w, &n[140..145]); let (mut m, mut q, mut v) = (vec![], vec![], vec![]); for i in 0..5 { let g = f(&w, &y[i].cells[0].nf, i as u8 & 3); q.push(g.1); m.push(if i < 4 { vec![i as u8] } else { vec![] }); v.push(if i < 4 { s[i].clone().with_paths(g.0) } else { s[i].clone() }); } let g = seal(v);
    mine(&mut w, &y, m.clone(), q.clone(), &[], &[g.clone()]).unwrap(); w.c.rewind(tip); mine(&mut w, &y[3..], m[3..].to_vec(), q[3..].to_vec(), &[], &[g.clone()]).unwrap(); w.skip(h + 63 - w.c.tip()); mine(&mut w, &y[..3], m[..3].to_vec(), q[..3].to_vec(), &[], &[g]).unwrap();
    println!("raw bytes {:?}", q.iter().map(|x| x.len()).collect::<Vec<_>>()); }
