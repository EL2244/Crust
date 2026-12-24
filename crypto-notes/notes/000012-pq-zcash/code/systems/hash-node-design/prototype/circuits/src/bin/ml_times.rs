//! ml_times F|S [sizes | large]: the registry with the ML-DSA circuits (Section BM.4 and Appendix C), as key, tab, number: times, or with a second argument the sizes in the small or the large setting. Times are medians in ms on one core.
//! SHAPE replaces the shape M. Keys come from the test generator, and signatures take no fresh randomness.
use circuits::{ml::{self, Class}, registry::*, tower::*, wallet::{flows::*, kit::*}}; use facts::{tree::Tree, *}; use rayon::prelude::*; use std::time::Instant; use step::{Coins, System};
fn time<T>(key: &str, n: usize, mut f: impl FnMut() -> Option<T>) -> (T, f64) { let t = Instant::now(); let mut o = f().expect(key); let n = n.max((12. / t.elapsed().as_secs_f64()).min(51.) as usize | 1); // grinding varies, so short jobs run more often
    let mut v: Vec<f64> = (0..n).map(|_| { let t = Instant::now(); o = f().expect(key); t.elapsed().as_secs_f64() * 1e3 }).collect(); v.sort_by(f64::total_cmp); println!("{key}\t{:.2}", v[n / 2]); (o, v[n / 2]) }
fn usage() -> ! { eprintln!("usage: ml_times F|S [sizes | large]"); std::process::exit(2) }
fn main() { let a: Vec<String> = std::env::args().collect(); let class = match a.get(1).map(|x| &x[..]) { Some("F") => Class::F, Some("S") => Class::S, _ => usage() };
    if a.len() > 3 || a.get(2).is_some_and(|x| x != "sizes" && x != "large") { usage() } let large = a.get(2).is_some_and(|x| x == "large"); let k = format!("{}mldsa_{}", if large { "large_" } else { "" }, a[1].to_lowercase());
    let cf = Config { p: if large { Params::LARGE } else { Params::SMALL }, shapes: if large { Shapes::LARGE } else { Shapes::SMALL }, system: System::Real, cyclic: false, tower: true }; let shape: &'static str = std::env::var("SHAPE").map_or(class.shape(), |s| s.leak());
    let r = class.registry(&cf, shape); let mut pv = Prover::new(&r, &cf, Coins::default()); pv.ranks = Ranks::ML; let pv = &pv;
    if a.len() > 2 { for e in r.e.iter().flatten() { println!("{k}_{}_calls\t{}\n{k}_{}_bytes\t{}", e.name, r.n[e.id].0.hash, e.name, r.size(e.id)); } let q = r.entry(ML).region.as_ref().unwrap();
        println!("{k}_region_equation_bits\t{}", q.x.as_ref().unwrap().e());
        return println!("{k}_region_blocks\t{}\n{k}_second_variables\t{}\n{k}_m_verifier\t{}\n{k}_m_bits\t{:.2}", q.nblk, r.format[ML].unwrap().n2, step::verifier_of(r.c[ML].as_ref().unwrap()).hash, r.entry(ML).shape.bits()); }
    let mut w = World::new(cf.p, 1); let ap = Account::new(&mut w.r, 1, 1); let plans: Vec<_> = (0..64).map(|_| w.payment(&ap, 1, [false; 2])).collect();
    let (one, two) = (ml::account(&mut w.r, class, 1, 1), ml::account(&mut w.r, class, 2, 3)); let (p1, p2) = (w.payment(&one.0, 1, [false; 2]), w.payment(&two.0, 1, [false; 2])); let dr = w.draw(0, 0);
    let v: Vec<Piece> = plans.par_iter().map(|p| Piece { obj: pv.pay(p, &[approve(pv, p, &p.all(), &[&ap])], None, &dr).unwrap().obj, tree: Tree::leaf(p.version_digest(&cf.p, dr.x, 0).unwrap()), anc: w.anc.digest() }).collect();
    rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap().install(|| {
        let s = [approve(pv, &plans[0], &plans[0].all(), &[&ap])]; time(&format!("{k}_pay_ap"), 9, || pv.pay(&plans[0], &s, None, &dr));
        for (key, (acct, keys), pl) in [("pay_new", &one, &p1), ("2of3", &two, &p2)] { let (m, s) = (pl.msg(&pl.all()), ml::signers(acct)); let sign = |i: usize| keys[i].sign(&Z, &acct.policy.ak, &m, &Z, &Z);
            if key == "pay_new" { time(&format!("{k}_device_sign"), 31, || sign(0)); } let sigs: Vec<Vec<u8>> = s.iter().map(|x| sign(x.index).unwrap()).collect();
            let h = time(&format!("{k}_{key}"), 7, || { let mut h = pv.null.clone(); for (x, g) in s.iter().zip(&sigs) { h = ml::absorb(pv, class, &h, &keys[x.index].pk, &m, g)?; }
                pv.pay(pl, &[Approval { positions: pl.all(), signers: s.clone() }], Some(&h), &dr) }).0; assert!(is_version(pv, &h, pl, &dr));
            if key == "pay_new" { let l = pv.steps(); for id in [ML, MLW] { let mut t: Vec<f64> = l.iter().filter(|x| x.0 == id).map(|x| x.2).collect(); t.sort_by(f64::total_cmp); println!("{k}_{}_step\t{:.2}", r.entry(id).name, t[t.len() / 2]); } } }
        time(&format!("{k}_check_one"), 51, || r.check(&v[0].obj).then_some(()));
        let (t, to, v) = (Tower::new(&r, cf.shapes, Coins::default()), Target { anc: w.anc, ring: &|_| None }, v.iter().collect::<Vec<_>>());
        let (wide, ms) = time(&format!("{k}_check_and_merge_64"), 3, || t.admit(&v, &to)); println!("{k}_each64\t{:.2}", ms / 64.);
        let mut want: Vec<Dg> = v.iter().map(|p| p.tree.root).collect(); want.sort(); let s = time(&format!("{k}_last64"), 3, || t.seal(&t.sort(wide.clone(), &to, &want)?)).0;
        time(&format!("{k}_check_seal"), 21, || r.check(&s.obj).then_some(())); }); }
