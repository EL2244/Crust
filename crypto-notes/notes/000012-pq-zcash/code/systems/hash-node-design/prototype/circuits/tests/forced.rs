//! Full-size provers forced through false witnesses, up to the seal, for a block of one payment. Each alters one thing at one level.
use circuits::{agg::AggWit, registry::*, tower::*, wallet::{build::{self, Entry, Ground, Pay, Prev}, flows::*, kit::*, open::*}}; use facts::{tree::Tree, values::at, *}; use prover::field::F; use step::{Cheat, Coins, Object, System};
#[test] fn none_is_accepted() { let cf = Config { p: Params::SMALL, shapes: Shapes::SMALL, system: System::Real, cyclic: false, tower: true }; let r = build(&cf);
    let (pv, mut w) = (Prover::new(&r, &cf, Coins::default()), World::new(cf.p, 1)); let (a, b) = (Account::new(&mut w.r, 1, 1), Account::new(&mut w.r, 1, 1)); let pl = w.payment(&a, 1, [false; 2]); let dr = w.draw(0, 0);
    let force = |id, rank, kids: &[&Object], x: &dyn std::any::Any, f: &dyn Fn(&mut Cheat)| { let mut c = Cheat { force: true, ..Default::default() }; f(&mut c); r.step_with(id, rank, kids, vec![], x, &pv.coins, &c) };
    // Pay on a plan, with the signature given
    let pay = |p: &Plan, s: &Signed| { let q = Pay { plan: p, items: std::array::from_fn(|i| p.items.get(i)), entries: [Entry::New; 4], source: None, prev: Prev::Empty, ground: Ground::Join, bare: false, ok: None, signer: Some(s), walk: None };
        force(PAY, 168, &[&pv.null.obj], &build::pay(&cf.p, pv.sg, &Tree::empty(), &dr, &q).unwrap().0, &|_| ()).unwrap() };
    let t = Tower::new(&r, cf.shapes, Coins::default()); let (to, anc) = (Target { anc: w.anc, ring: &|_| None }, w.anc.digest());
    // the tower over v, claiming the digest d; level and f alter one step
    let up = |v: &Object, d: Dg, level: usize, f: &dyn Fn(&mut Cheat), edit: &dyn Fn(&mut AggWit)| { let mut x = t.witness(DR, &[&Piece { obj: v.clone(), tree: Tree::leaf(d), anc }], &to, &[]).unwrap().0; edit(&mut x); let g = |l: usize| move |c: &mut Cheat| if l == level { f(c) };
        (|| { let o = force(DR, 185, &[v; 4], &x, &g(0))?; let o = force(TOP, 254, &[&o], &(), &g(1))?; force(SEAL, 255, &[&o], &(), &g(2)) })().is_some_and(|s| r.check_bytes(&s.encode(), &at(&d, &x.anc.digest()))) };
    let s = a.sign(pv.sg, &pl.msg(&pl.all())).remove(0); let (v, d) = (pay(&pl, &s), pl.version_digest(&cf.p, dr.x, 0).unwrap()); assert!(up(&v, d, 9, &|_| (), &|_| ())); let mut n = 0;
    let mut refuse = |x: bool| { assert!(!x, "attack {n}"); n += 1; };
    // false payments
    let edits: [&dyn Fn(&mut Plan); 6] = [&|p| p.vbal += 1, &|p| p.m[0] ^= 1, &|p| if let Item::Output(o) = &mut p.items[2] { o.v += 1 }, &|p| if let Item::Fee(f) = &mut p.items[3] { f.w += 1 },
        &|p| if let Item::Spend(s) = &mut p.items[0] { s.dl = 1 }, &|p| p.flo = 1];
    for e in edits { let mut p = pl.clone(); e(&mut p); refuse(up(&pay(&p, &s), p.version_digest(&cf.p, dr.x, 0).unwrap(), 9, &|_| (), &|_| ())); }
    refuse(up(&pay(&pl, &Signed { sig: b.sign(pv.sg, &pl.msg(&pl.all())).remove(0).sig, ..s.clone() }), d, 9, &|_| (), &|_| ()));
    // altered children
    let changes: [&dyn Fn(&mut Object); 5] = [&|o| o.root = at(&[3; 4], &anc), &|o| o.acc[0] ^= 1, &|o| *o.acc.last_mut().unwrap() ^= 1, &|o| o.proof[900] ^= 1, &|o| o.rank = 172];
    for (i, c) in changes.iter().enumerate() { let mut o = v.clone(); c(&mut o); refuse(up(&o, if i == 0 { [3; 4] } else { d }, 9, &|_| (), &|_| ())); }
    refuse(up(&v, [3; 4], 9, &|_| (), &|_| ())); refuse(up(&v, d, 9, &|_| (), &|x| x.anc.k += 1)); refuse(up(&v, d, 9, &|_| (), &|x| x.anc.w = [2; 4]));
    // dishonest steps
    for l in 0..3 { refuse(up(&v, d, l, &|c| c.value = F::ONE, &|_| ())); refuse(up(&v, d, l, &|c| c.own_reg = Some([4; 4]), &|_| ())); refuse(up(&v, d, l, &|c| c.reg = Some([4; 4]), &|_| ())); }
    refuse(up(&v, d, 1, &|c| c.root = Some([5; 4]), &|_| ())); refuse(up(&v, d, 1, &|c| c.commitment = Some([5; 4]), &|_| ())); refuse(up(&v, d, 1, &|c| c.masked = Some([5; 4]), &|_| ()));
    refuse(up(&v, d, 1, &|c| c.pick = Some(vec![1, 0, 0]), &|_| ())); refuse(up(&v, d, 1, &|c| c.pick = Some(vec![1, 1, 0]), &|_| ())); refuse(up(&v, d, 1, &|c| c.circuit = Some(REL), &|_| ()));
    assert_eq!(n, 30); }
