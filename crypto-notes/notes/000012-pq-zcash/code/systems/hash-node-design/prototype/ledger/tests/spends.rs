//! Attacks on the supply with true facts, and false witnesses forced through the real provers.
mod common; use common::*;
use circuits::{tower::{Piece, Target}, wallet::{build::{self, Entry, Ground, Prev}, open::Item}}; use facts::{tree::Tree, values::at}; use step::{Cheat, Coins};
type W = World<Toy>;
fn until(w: &mut W, t: u64) { while w.c.next() < t { w.idle(1); } }
/// Spend note n of user 0 at the default anchor, whether or not it is spent, and mine it without a relay.
fn spend(w: &mut W, n: usize, x: Option<u64>) -> Res<()> { let (i, z) = (w.users[0].w.notes[n].clone(), w.rng.dg()); let p = w.users[0].w.build(&w.c, &[0], Some(vec![i]), &[w.payee(1, 1000)], X::default(), vec![], 1, &z)?;
    let mut a = Approved::default(); w.approve(&p, 0, 0, &[0], &mut a)?; let v = w.prove_at(0, &p, &a, p.h, x.unwrap_or(w.c.rules.default_x(p.h)), 0)?.0; let b = w.force(&[v], p.h)?; w.apply(b) }
fn start() -> W { let mut w = standin(short(), 6); let (a, _) = (w.user(1), w.user(1)); w.filler = 2; w.mint(&[(a, 0, 5000), (a, 0, 4000)]); w.settle(); w }
#[test] fn the_cases_of_theorem_d() { let twice = |t1, x1, t2, x2| { let mut w = start(); until(&mut w, t1); spend(&mut w, 0, Some(x1)).unwrap(); until(&mut w, t2); spend(&mut w, 0, Some(x2)) };
    attack(&["K4.tg1"], || twice(10, 15, 20, 27)); attack(&["K4.tg0"], || twice(10, 15, 40, 47)); attack(&["K4.bw"], || twice(28, 35, 30, 31));
    for t in [60, 64, 72, 80, 100, 200] { assert!(twice(10, 15, t, t + 4 | 3).is_err() && twice(40, 47, t + 32, t + 36 | 3).is_err()); } }
/// With slots that follow G, lowering G from 8 to 5 drops a recorded nullifier from its epoch, and the note is spent again two epochs later.
#[test] fn slots_do_not_follow_the_life_of_versions() { let run = || { let mut w = start(); until(&mut w, 40); spend(&mut w, 0, None).unwrap(); w.c.rules.p.g = 5; until(&mut w, 116); spend(&mut w, 0, None) };
    assert!(run() == Err("history.ready") && without(&["K5.slot"], run).is_ok()); }
#[test] fn forks_yield_nothing() { for seed in 0..4 { ledger::search::run(&mut standin(short(), seed), 150).unwrap(); } }

/// A false Pay is proved by force, merged, wrapped and sealed by force; neither the relay nor a validator accepts it.
#[test] fn false_witnesses_forced_to_the_seal() { let r = short(); let cf = config(&r, System::Real, Shapes::TEST); let mut w = W::new(r, cf, Box::leak(Box::new(build(&cf))), 7); let (a, b) = (w.user(1), w.user(1)); w.mint(&[(a, 0, 5000), (a, 0, 4000)]); w.settle();
    let p = w.build(a, &[0], &[w.payee(b, 1000)]).unwrap(); let mut ap = Approved::default(); w.approve(&p, 0, a, &[a], &mut ap).unwrap(); let (h, x) = draw(&w.c, &p).unwrap(); let force = Cheat { force: true, ..Default::default() };
    type Edit<'a> = &'a dyn Fn(&mut Tx, &mut circuits::wallet::apps::PayWit);
    let cases: [(&str, u64, Edit); 6] = [("honest", 0, &|_, _| ()), ("fee above the cap", 1201, &|_, _| ()), ("a note that was never made", 0, &|_, q| q.acts[0].path[0].1[0] ^= 1), ("no signature", 0, &|_, q| q.signer.check = circuits::wallet::sig::Scheme::Real.filler()),
        ("value from nothing", 0, &|t, q| { t.vbal += 1; q.vbal += 1 }), ("another sighash", 0, &|t, _| t.slots[0].ho ^= 1)];
    for (name, fee, edit) in cases { let (o, view, mut tx) = (p.opened(), w.view(a, h), p.version(&w.cf.p, x, fee, &[])); let items: [Option<&Item>; 4] = std::array::from_fn(|i| o.items.get(i));
        let q = build::Pay { plan: &o, items, entries: [Entry::New; 4], source: None, prev: Prev::Empty, ground: Ground::Join, bare: false, ok: None, signer: Some(&ap.masks[0].signers[0]), walk: None };
        let mut wit = build::pay(&w.cf.p, w.scheme(), &Tree::empty(), &view.draw(&tx), &q).unwrap().0; edit(&mut tx, &mut wit); let m = sighash_of(&tx.effecting(), &[]); wit.m = m;
        let go = |id, rank, kids: &[&step::Object], x: &dyn std::any::Any| w.reg.step_with(id, rank, kids, vec![], x, &Coins::default(), &force).unwrap();
        let obj = go(PAY, version_rank(w.c.rules.rung(&tx)), &[&w.null], &wit); let (vd, anc) = (tx.vd(&m), w.c.anchor(h).digest()); assert_eq!(obj.root, at(&vd, &anc), "{name}");
        let piece = Piece { obj, tree: Tree::leaf(vd), anc }; let aw = w.tower().witness(DR, &[&piece], &Target { anc: *w.c.anchor(h), ring: &|_| None }, &[]).unwrap().0;
        let seal = go(SEAL, 255, &[&go(TOP, 254, &[&go(DR, 185, &[&piece.obj; 4], &aw)], &())], &());
        let blk = w.c.finish(Block { txs: vec![tx.clone()], stamps: vec![Stamp { h, object: seal.encode() }], ..Default::default() }); let got = (Pool::default().admit(w.reg, &w.c, Version { tx, h, object: piece.obj.encode() }, false).map(|_| ()), w.c.clone().apply(w.reg, &blk));
        assert_eq!(got, if name == "honest" { (Ok(()), Ok(())) } else { (Err("relay.check"), Err("K1.check")) }, "{name}"); println!("{name}: {got:?}"); } }
