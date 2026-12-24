//! wallet_times [small | pay | large | cyclic | long]: the wallet's rows of Appendix C, as key, tab, median in ms. Run it on one core.
use circuits::{registry::*, sync::{cache, sim}, wallet::{build::final_keys, flows::*, kit::*, open::*}}; use facts::{tree::Tree, *}; use std::time::Instant; use step::{Coins, System};
fn time<T>(key: &str, n: usize, mut f: impl FnMut() -> Option<T>) -> T { let t = Instant::now(); let mut o = f().expect(key); let n = n.max((12. / t.elapsed().as_secs_f64()).min(51.) as usize | 1); // grinding varies, so short jobs run more often
    let mut v: Vec<f64> = (0..n).map(|_| { let t = Instant::now(); o = f().expect(key); t.elapsed().as_secs_f64() * 1e3 }).collect(); v.sort_by(f64::total_cmp); println!("{key}\t{:.2}", v[n / 2]); o }
/// A history in which the plan's old notes are born in epoch 2, and the host's paths for it.
fn history(w: &mut World, pl: &Plan) -> cache::Paths { let mut s = sim::World::new(&w.p, 4, 7); let mut h = cache::Paths::new(&w.p, 0, Z);
    let notes: Vec<cache::Note> = pl.items.iter().enumerate().filter_map(|(i, x)| match x { Item::Spend(s) => Some(cache::Note { cm: s.note.cm(), e0: s.note.e0, k: s.note.key(), value: s.note.v, position: i as u64, birth: Default::default(), paths: vec![] }), _ => None }).collect();
    for j in 0..K { s.close(&notes.iter().filter(|n| n.e0 == j).map(|n| n.cm).collect::<Vec<_>>(), &[]); assert!(s.serve(&mut h, &notes)); } w.anc.t = [s.before(K), s.before(K - 1)]; h }
/// Ready: the tail over the old inputs, and arr.
fn ready(pv: &Prover, h: &cache::Paths, c: &mut cache::Cache, fixed: &cache::Held) -> Option<Held> { let (t, facts) = c.ready(&mut cache::Prover::new(pv.r, pv.coins.clone()), h, fixed, &h.notes.keys().copied().collect::<Vec<_>>())?;
    pv.pick(&Held { obj: (*t.obj).clone(), tree: t.tree }, &facts.iter().map(|s| Tree::leaf(s.fact())).collect::<Vec<_>>(), Some(pv.ranks.notes)) }
fn usage() -> ! { eprintln!("usage: wallet_times [small | pay | large | cyclic | long]"); std::process::exit(2) }
fn main() { let mode = std::env::args().nth(1).unwrap_or("small".into()); let large = mode == "large"; if !["small", "pay", "large", "cyclic", "long"].contains(&&mode[..]) { usage() }
    let cf = Config { p: if large { Params::LARGE } else { Params::SMALL }, shapes: if large { Shapes::LARGE } else { Shapes::SMALL }, system: System::Real, cyclic: mode == "cyclic", tower: false };
    let t = Instant::now(); let r = build(&cf); r.dense(PAY); let setup = t.elapsed().as_secs_f64() * 1e3; let pv = &Prover::new(&r, &cf, Coins::default());
    let mut w = World::new(cf.p, 1); let one = Account::new(&mut w.r, 1, 1); let pl = w.payment(&one, 1, [false; 2]); let ap = [approve(pv, &pl, &pl.all(), &[&one])]; let dr = w.draw(0, 0);
    if large { let v = time("large_pay", 15, || pv.pay(&pl, &ap, None, &dr)); return time("large_check", 101, || r.check(&v.obj).then_some(())); }
    if mode == "cyclic" { let v = pv.pay(&pl, &ap, None, &dr).unwrap(); return drop(time("rerandomize", 9, || r.check(&v.obj).then(|| pv.rerandomize(&v, &pl.view(&[]), &dr))?)); }
    if mode == "long" { let pl = w.payment(&one, 60, [false; 2]); let (ap, dr) = ([approve(pv, &pl, &pl.all(), &[&one])], w.draw(0, 0)); return drop(time("cells60", 3, || pv.pay(&pl, &ap, None, &dr))); }
    println!("setup_wallet\t{setup:.0}");
    time("device_sign", 15, || pv.sg.sign(&one.seeds[0], &[], &pl.m, &Z, &Z));
    let v = time("pay_new", 15, || pv.pay(&pl, &ap, None, &dr)); assert!(is_version(pv, &v, &pl, &dr));
    time("check_one", 101, || r.check(&v.obj).then_some(())); time("verify_one", 101, || r.verify(&v.obj).then_some(()));
    if mode == "pay" { return; }
    let tape = Prover::new(&r, &cf, Coins { tape: true, ..Default::default() }); time("pay_new_os_bytes", 9, || tape.pay(&pl, &ap, None, &dr));
    let b = time("b_alone", 9, || pv.bundle(&pl, &ap, None, &dr)); let f = time("facts_alone", 9, || pv.facts(&pl, None, &dr, Some(pv.ranks.hand_off)));
    time("join_stranger", 9, || (r.check(&b.obj) && r.check(&f.obj)).then(|| pv.join_halves(&f, &b, &pl.view(&[]), &dr))?);
    time("fee_change", 9, || pv.bump(&v, &pl, &w.draw(4, 1)));
    for (key, t, n) in [("t2of3", 2, 3), ("t7of15", 7, 15)] { let a = Account::new(&mut w.r, t, n); let pl = w.payment(&a, 1, [false; 2]); let ap = [approve(pv, &pl, &pl.all(), &[&a])]; time(key, 7, || pv.pay(&pl, &ap, None, &w.draw(0, 0))); }
    let two = w.payment(&one, 2, [false; 2]); let ap2 = [approve(pv, &two, &two.all(), &[&one])]; time("two_cells", 7, || pv.pay(&two, &ap2, None, &w.draw(0, 0)));
    for (key, a) in [("pay_old", one.clone()), ("t7of15_old", Account::new(&mut w.r, 7, 15))] { let pl = w.payment(&a, 1, [true; 2]); let h = history(&mut w, &pl); let ap = approve(pv, &pl, &pl.all(), &[&a]);
        let mut sp = cache::Prover::new(&r, Coins::default()); let (fixed, mut c, dr, s) = (sp.fixed().unwrap(), cache::Cache::new(1, false, 0), w.draw(0, 0), &ap.signers); assert!(c.session(&mut sp, &h));
        let k = time(&format!("{key}_before"), 7, || pv.signers(pv.start(Some(&ready(pv, &h, &mut c, &fixed)?)), &pl.msg(&pl.all()), &s[..s.len() - 1]));
        let v = time(&format!("{key}_after"), 7, || pv.after_approval(pv.before_approval(k.clone(), &pl, final_keys(s), &dr)?, &pl, &s[s.len() - 1..], &dr)); assert!(is_version(pv, &v, &pl, &dr));
        if key == "pay_old" { time("renewal", 7, || pv.pay(&pl, &[ap.clone()], Some(&k.held), &Draw { x: dr.x + 16, ..dr })); } }
    // two co-payers in one cell: party 0 sends its part and its facts; party 1 makes its part, closes and joins
    let j = joint(&mut w, 2, &[1, 0, 0, 1], &[0, 1]); let dr = w.draw(0, 0); let ap: Vec<Approval> = (0..2).map(|p| approve(pv, &j.plan, &j.masks[p], &[&j.accounts[p]])).collect();
    let part = |p: usize| pv.part(&j.view(p), &ap[p..p + 1], &j.seats[p], None).map(|(h, s)| (h, s, j.seats[p].tags()));
    let (p0, f0) = time("copay2_each", 5, || Some((part(0)?, pv.own_facts(&j.view(0), None, &dr)?)));
    time("copay2_join", 5, || pv.join_cell(&f0[0], &pv.close(&j.plan.view(&[]), &[p0.clone(), part(1)?])?, &j.view(1), None, &dr));
    for (key, np, owner, spends) in [("copay2_stranger", 2, &[0, 0, 2, 0, 1, 1, 1, 1], &[0, 4][..]), ("copay3_stranger", 3, &[0, 1, 3, 0, 2, 1, 2, 2], &[0, 1, 4])] {
        let j = joint(&mut w, np, owner, spends); let (dr, closed) = (w.draw(0, 0), j.plan.view(&[])); let parts = j.parts(pv).unwrap();
        let o: Vec<Held> = (0..np).flat_map(|p| pv.own_facts(&j.view(p), None, &dr).unwrap()).collect(); let facts: Vec<Dg> = j.plan.items.iter().map(|i| i.fact(&cf.p, dr.x, dr.fee).unwrap()).collect();
        time(key, 3, || pv.assemble(&o, &pv.close(&closed, &parts)?, &closed, &facts, &dr)); } }
