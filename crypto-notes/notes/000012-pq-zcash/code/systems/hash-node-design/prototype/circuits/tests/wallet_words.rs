//! The search for unconstrained words in the wallet's applications. Static: no key, counter, flag or adder output is free.
//! Dynamic: change each free word of an honest witness, recompute all the others, and sort the results.
use circuits::{registry::*, wallet::{apps::*, build::{self, Entry, Ground, PartState, Pay, Prev, WalkState}, kit::*, open::*, sig::Scheme}};
use facts::{tree::Tree, values::*, *}; use prover::circuit::*; use rayon::prelude::*; use std::collections::BTreeMap; use wirecheck::{analyse, Def, Lc, Row};
const P: Params = Params::SMALL; const S: Scheme = Scheme::Real;
fn rows(c: &Circuit, s: usize) -> Vec<Lc> { let mut o = vec![];
    for n in 0..c.rep[s].ptr.len() { for k in 0..1u32 << c.kb { o.push(c.rep[s].row(n).iter().map(|e| (if e.0 as usize >> 8 >= c.tb { e.0 + 256 * k } else { e.0 }, e.1 .0)).collect()); } }
    for n in 0..c.top[s].ptr.len() { o.push(c.top[s].row(n).iter().map(|e| (e.0, e.1 .0)).collect()); } o }
/// The child's root is a constant of the run, and the export is public. Returns the values of the words whose change gives another export.
fn search(name: &str, root: &Dg, app: &dyn Fn(&mut Cx, &Dv) -> Dv) -> Vec<u64> { let sh = Shape::parse(Shapes::TEST.c);
    let write = |c: &mut Cx| { let r = c.cd(root); let o = app(c, &r); for i in 0..4 { c.public(1 + i, &o[i]); } };
    ORDER.set(Some(vec![])); let mut c = Cx::new(Mode::Setup, &sh); write(&mut c); let ci = c.finish().1.unwrap(); let ord = ORDER.take().unwrap();
    let mut m: Vec<Vec<Lc>> = (0..NS).map(|s| rows(&ci, s)).collect(); let mut v = vec![];
    for i in 0..m[0].len() { let mut f = |s: usize| std::mem::take(&mut m[s][i]); v.push(Row { p: vec![(f(0), f(1))], c: f(2) }); }
    for l in std::mem::take(&mut m[3]) { v.push(Row { p: vec![], c: l }); }
    for i in 0..m[S_DC].len() { let mut f = |s: usize| std::mem::take(&mut m[s][i]); v.push(Row { p: (0..8).map(|k| (f(S_DA + k), f(S_DB + k))).collect(), c: f(S_DC) }); }
    let g = analyse(v, &ord, sh.one(), sh.zb() as u32, sh.cap() as u32, 256); assert!(g.err.is_empty(), "{name}: {:?}", &g.err[..g.err.len().min(4)]);
    let free: Vec<u32> = ord.iter().copied().filter(|c| g.def[*c as usize] == Def::Free).collect(); assert!(free.iter().all(|c| !(166..168).contains(&(c & 255)) && !(176..180).contains(&(c & 255))), "{name}: free key, counter or flags");
    let mut c = Cx::new(Mode::Witness, &sh); write(&mut c); let t = c.finish().0; assert!(t.ok, "{name}: {:?}", base::failed()); let at = |c: u32| t.w[(c >> 8) as usize * sh.stride() + (c & 255) as usize];
    let (u0, r) = g.run(at); assert!(r.iter().all(|x| *x == 0) && ord.iter().all(|c| u0[*c as usize] == at(*c))); let o = g.one as usize;
    // 0: refused; 1: the same export; 2: another export
    let k: Vec<u8> = free.par_iter().map(|f| [1, 2, 1 << 40, 1 << 63].iter().take(if g.boo[*f as usize] { 1 } else { 4 }).map(|m| { let (u, r) = g.run(|c| at(c) ^ if c == *f { *m } else { 0 }); if r.iter().any(|x| *x != 0) { 0 } else if u[o..o + 8] == u0[o..o + 8] { 1 } else { 2 } }).max().unwrap()).collect();
    let mut n: BTreeMap<u8, usize> = BTreeMap::new(); for x in &k { *n.entry(*x).or_default() += 1; }
    println!("{name}.free\t{}\n{name}.refused\t{}\n{name}.idle\t{}\n{name}.another_export\t{}", free.len(), n.get(&0).unwrap_or(&0), n.get(&1).unwrap_or(&0), n.get(&2).unwrap_or(&0));
    if std::env::var("WORDS").is_ok() { println!("{:?}", free.iter().zip(&k).filter(|x| *x.1 == 2).map(|x| { let i = ord.iter().position(|c| c == x.0).unwrap(); (ord[..i].iter().filter(|c| *c & 255 == 184).count(), x.0 & 255, g.boo[*x.0 as usize], at(*x.0) % 1000) }).collect::<Vec<_>>()); }
    free.iter().zip(&k).filter(|x| *x.1 == 2).map(|x| at(*x.0)).collect() }
/// The words that give another export are the given number of small words and words of the listed values. Each is named where it is counted, and leaves the export true.
/// WORDS=1 prints the hash call, column and value of each.
fn only(name: &str, got: Vec<u64>, small: usize, allowed: &[&[u64]]) { let a = allowed.concat(); let rest: Vec<u64> = got.into_iter().filter(|x| *x < 64 || !a.contains(x)).collect();
    assert!(rest.len() == small && rest.iter().all(|x| *x < 64), "{name}: {rest:?}"); }

#[test] fn words() { let mut w = World::new(P, 1); let a = Account::new(&mut w.r, 1, 1);
    let pl = w.payment(&a, 1, [true, false]); let two = w.payment(&a, 3, [false; 2]); let j = joint(&mut w, 2, &[0, 0, 2, 0, 1, 1, 1, 1], &[0, 4]); w.anc.r[0] = w.r.dg(); w.anc.r[2] = w.r.dg(); let old = w.anc; w.block(&[]);
    let (dr, an) = (w.draw(0, 0), w.anc.words()); let q = |entries, source, prev, ground, signer| Pay { plan: &pl, items: std::array::from_fn(|i| pl.items.get(i)), entries, source, prev, ground, bare: false, ok: None, signer, walk: None };
    let Item::Spend(s) = pl.items[0] else { panic!() }; let t = Tree::sn(Tree::leaf(w.note_fact(&s.note)), Tree::leaf([3; 4])); let sg = a.sign(S, &pl.msg(&pl.all()));
    let (x, out) = build::pay(&P, S, &t, &dr, &q([Entry::New; 4], None, Prev::Empty, Ground::Join, sg.first())).unwrap();
    // the anchor's fields that no spend reads; the output off, the fee off, b alone
    only("pay", search("pay", &t.root, &|c, r| pay(c, &P, S, r, &x)), 3, &[&an]);
    let facts::tree::Node::At(u, _) = &*out.node else { panic!() }; let v = Tree::at(u.clone(), old.digest()); let (x, _) = build::pay(&P, S, &v, &w.draw(4, 1), &q([Entry::Kept, Entry::Kept, Entry::Kept, Entry::New], Some(&v), Prev::Below, Ground::Source, None)).unwrap();
    // the anchor outside its ring, with its epoch; the fee off, b dropped, three entries dropped, b alone
    only("bump", search("bump", &v.root, &|c, r| pay(c, &P, S, r, &x)), 7, &[&an]);
    let mut k = WalkState { ak: [a.policy.ak, Z, Z, Z], ..Default::default() }; let (c0, t0) = build::cell(&P, &t, &dr, &two.items[..4], &mut k, true, None).unwrap(); let c1 = build::cell(&P, &t0, &dr, &two.items[4..8], &mut k, true, Some(t0.halves().unwrap().1)).unwrap().0;
    // in the second cell: skip, another expiry in the epoch, two outputs off, two bits of Keep
    let x = [c0, c1]; only("cell2", search("cell2", &t.root, &|c, r| cell2(c, &P, r, &x)), 6, &[]);
    let (mask, acc) = (&j.masks[2], &j.accounts[2]); let (m, sg) = (j.plan.msg(mask), acc.sign(S, &j.plan.msg(mask))); let (x, t, ok) = build::sig(S, 4, &Tree::empty(), None, &m, &sg[..1]).unwrap();
    // skip; another policy that lists the same key, by its threshold or the other half of its tree
    only("sigf", search("sigf", &Z, &|c, _| sigf(c, S, &x)), 2, &[&acc.policy.tree[3][1]]);
    let (w1, t1, ok) = build::sig(S, 1, &t, Some(&ok), &m, &sg[1..]).unwrap(); let (w2, t2, p) = build::part(&t1, &j.plan, mask, &mut WalkState { ak: ok.ak, ..Default::default() }, 2, Some(&ok)).unwrap();
    let (w3, _, _) = build::mix(&t2, &j.plan, &[p.unwrap()], Some(&j.seats[0]), true).unwrap(); let x = CoWit { sig: w1, part: w2, mix: w3 };
    // skip Mix, 16 edges on or off, bare
    only("co", search("co", &t.root, &|c, r| co(c, S, r, &x)), 18, &[]);
    let parts: Vec<_> = [vec![0, 1, 2, 3], vec![4, 5, 6, 7]].iter().zip(&j.seats).map(|(s, seat)| { let p = PartState { n1: 8, cnt: 4, p: 0, z: 5, cov: j.plan.mask(s), shared: shared(&j.plan.m, &j.plan.com, 1), d: list_digest(&j.plan.list()), row: Z };
        (build::mix(&Tree::leaf(p.fact()), &j.plan, &[p], Some(seat), true).unwrap().2, seat.tags()) }).collect();
    let t = Tree::sn(Tree::sn(Tree::leaf(parts[0].0.fact()), Tree::leaf(parts[1].0.fact())), v.clone()); let (mut cl, b0) = build::close(&t, &j.plan, &parts).unwrap(); cl.keep.keep = 1; let t1 = Tree::sn(t.clone(), b0.halves().unwrap().1.clone());
    let f: Vec<Dg> = pl.items.iter().map(|i| i.fact(&P, dr.x, 0).unwrap()).collect(); let x = FinWit { close: cl, asm: build::asm(&t1, &dr, &f, None).unwrap().0 };
    // skip Asm, the anchor outside its ring with its epoch, four quads on or off, Keep
    only("fin", search("fin", &t.root, &|c, r| fin(c, r, &x)), 7, &[&an]);
    let x = build::pick(&P, &t, &[v.clone(), Tree::leaf(parts[0].0.fact())]).unwrap().0;
    // the two other forms
    only("pick", search("pick", &t.root, &|c, r| pick8(c, &P, r, &x)), 2, &[]);
}
