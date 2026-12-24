//! tower_times N [unpinned | large | cyclic | sizes]: the aggregator's rows of Appendix C and Section BA.3, on N real payments, as key, tab, median in ms.
//! The payments are proved on all cores and the rest is timed on one.
use circuits::{registry::*, tower::*, wallet::{flows::*, kit::*}}; use facts::{tree::Tree, *}; use rayon::prelude::*; use std::{collections::BTreeMap, time::Instant}; use step::{Coins, System};
fn time<T>(n: usize, mut f: impl FnMut() -> Option<T>) -> (T, f64) { let mut o = None;
    let mut v: Vec<f64> = (0..n).map(|_| { let t = Instant::now(); o = f(); t.elapsed().as_secs_f64() * 1e3 }).collect(); v.sort_by(f64::total_cmp); (o.unwrap(), v[n / 2]) }
fn show<T>(key: &str, x: (T, f64)) -> T { println!("{key}\t{:.2}", x.1); x.0 }
fn usage() -> ! { eprintln!("usage: tower_times N [unpinned | large | cyclic | sizes]"); std::process::exit(2) }
fn main() { let a: Vec<String> = std::env::args().collect(); let (n, mode): (usize, &str) = (a.get(1).and_then(|x| x.parse().ok()).unwrap_or_else(|| usage()), a.get(2).map_or("", |s| s));
    if !["", "unpinned", "large", "cyclic", "sizes"].contains(&mode) { usage() } let pre = if mode.is_empty() { String::new() } else { format!("{mode}_") };
    let cf = Config { p: if mode == "large" { Params::LARGE } else { Params::SMALL }, shapes: match mode { "unpinned" => Shapes::UNPINNED, "large" => Shapes::LARGE, _ => Shapes::SMALL }, system: System::Real, cyclic: mode == "cyclic", tower: true };
    let one = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap(); let t0 = Instant::now(); // without the pin two wallet proofs do not fit in shape B, so that registry lists only null, pay and the tower
    let list = || { let mut t = table(&cf, &[]); if mode == "unpinned" { t.retain(|e| [NULL, PAY].contains(&e.id) || e.id >= WR); t[1].slots[0].ids = vec![NULL, PAY]; } t };
    let r = one.install(|| from_table(&cf, list())); let setup = t0.elapsed().as_secs_f64() * 1e3;
    if mode == "sizes" { for e in r.e.iter().flatten() { println!("{0}_calls\t{1}\n{0}_application\t{2}\n{0}_room\t{3}\n{0}_bytes\t{4}", e.name, r.n[e.id].0.hash, r.n[e.id].1, e.shape.cap() - e.shape.zb() - 1, r.size(e.id)); } return; }
    let pv = &Prover::new(&r, &cf, Coins::default()); let mut w = World::new(cf.p, 1); let ap = Account::new(&mut w.r, 1, 1);
    // notes are born in blocks of their own, so the first half is proved under an earlier anchor than the second
    let mut v: Vec<Piece> = vec![]; let plans: Vec<_> = (0..n).map(|_| w.payment(&ap, 1, [false; 2])).collect();
    for half in plans.chunks(n.div_ceil(2)) { let dr = w.draw(0, 0); v.par_extend(half.par_iter().map(|p| Piece { obj: pv.pay(p, &[approve(pv, p, &p.all(), &[&ap])], None, &dr).unwrap().obj, tree: Tree::leaf(p.version_digest(&cf.p, dr.x, 0).unwrap()), anc: w.anc.digest() })); w.block(&[]); }
    let anc = w.anc; let then = w.ring.clone(); w.block(&[]); let now = |x: &Dg| w.ring.find(x); let later = Target { anc: w.anc, ring: &now };
    let ring = |x: &Dg| then.find(x); let (to, v, t) = (Target { anc, ring: &ring }, v.iter().collect::<Vec<_>>(), Tower::new(&r, cf.shapes, Coins::default()));
    let sorted = |s: &[&Piece]| { let mut d: Vec<Dg> = s.iter().map(|p| p.tree.root).collect(); d.sort(); d };
    one.install(|| { t.seal(&t.sort(t.first(&v[..n.min(64)], &to).unwrap(), &to, &sorted(&v[..n.min(64)])).unwrap()); t.seal(&t.descend(&v[..1], &[], &[], &to, &sorted(&v[..1])).unwrap()); t.log.lock().unwrap().clear();
        if mode == "cyclic" { let (s, w) = (&v[..6], sorted(&v[..6])); let a = t.release(&t.descend(s, &[], &[], &to, &w).unwrap()).unwrap();
            return drop(show("rerandomize_aggregate6", time(5, || { r.check(&a.obj).then_some(())?; t.release(&t.descend(&[], &[&a], &[], &to, &w)?) }))); }
        println!("{pre}setup\t{setup:.0}"); show(&format!("{pre}check_one"), time(101, || r.check(&v[0].obj).then_some(())));
        let s = show(&format!("{pre}block1"), time(5, || t.seal(&t.descend(&v[..1], &[], &[], &to, &sorted(&v[..1]))?))); show(&format!("{pre}check_seal"), time(31, || r.check(&s.obj).then_some(())));
        for k in [64, 512, 1536].into_iter().filter(|k| *k <= n) { let (want, reps) = (sorted(&v[..k]), if k > 512 { 1 } else { 3 });
            let (wide, ms) = time(reps, || t.admit(&v[..k], &to)); println!("{pre}each{k}\t{:.2}", ms / k as f64);
            show(&format!("{pre}last{k}"), time(3, || t.seal(&t.sort(wide.clone(), &to, &want)?)));
            if k < 1536 { show(&format!("{pre}sorted_first_total{k}"), time(reps, || { v[..k].iter().all(|p| r.check(&p.obj)).then_some(())?; t.seal(&t.descend(&v[..k], &[], &[], &to, &want)?) })); }
            if k >= 512 { let rel = t.release(&t.sort(wide.clone(), &to, &want).unwrap()).unwrap();
                show(&format!("unmerge{k}"), time(3, || t.top(&t.descend(&[], &[&rel], &[], &to, &want[5..])?)));
                if k == 512 { show("lift512", time(3, || t.top(&t.descend(&[], &[&rel], &[], &later, &want)?))); show("reseal512", time(3, || t.seal(&t.sort(wide.clone(), &later, &want[5..])?))); } } }
        if !mode.is_empty() { return; }
        let two = [v[0], v[n - 1]]; let top = show("merge_lift_two_versions", time(5, || t.top(&t.descend(&two, &[], &[], &to, &sorted(&two))?))); show("seal", time(9, || t.wrap(SEAL, None, &top)));
        let r3 = show("release3", time(5, || t.release(&t.descend(&v[..3], &[], &[], &to, &sorted(&v[..3]))?))); show("check_aggregate", time(31, || r.check(&r3.obj).then_some(())));
        let other = t.release(&t.descend(&v[3..6], &[], &[], &later, &sorted(&v[3..6])).unwrap()).unwrap(); show("merge_lift_two", time(5, || t.top(&t.descend(&[], &[&r3, &other], &[], &later, &sorted(&v[..6]))?)));
        show("output_check_seal", time(31, || (r.check(&s.obj) && step::fold::decide(&r.c, r.format[SEAL]?, r.dense(SEAL))).then_some(())));
        show("output_check_pay", time(31, || (r.check(&v[0].obj) && step::fold::decide(&r.c, r.format[PAY]?, r.dense(PAY))).then_some(())));
        show("block16", time(3, || t.seal(&t.descend(&v[..16], &[], &[], &to, &sorted(&v[..16]))?)));
        let mut by: BTreeMap<usize, Vec<f64>> = BTreeMap::new(); for (id, ms) in t.log.lock().unwrap().iter() { by.entry(*id).or_default().push(*ms); }
        for (id, mut x) in by { x.sort_by(f64::total_cmp); println!("{}_step\t{:.1}", r.entry(id).name, x[x.len() / 2]); } }); }
