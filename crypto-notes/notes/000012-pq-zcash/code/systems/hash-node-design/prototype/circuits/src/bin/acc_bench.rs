//! acc_bench: Check, the accumulators and the steps of the tower on the full registry, with the plain and the tuned kernels.
//! Pay is the stand-in application (one signature check and filler). Times are medians in ms on one thread.
use circuits::{registry::*, tower::*};
use facts::{tree::Tree, values::{self, Anchor}, *};
use prover::tuned;
use rayon::prelude::*;
use std::time::Instant;
use step::*;

fn median<T>(n: usize, mut f: impl FnMut() -> T) -> (f64, T) {
    let mut v = vec![];
    let mut o = f();
    for _ in 0..n {
        let t = Instant::now();
        o = f();
        v.push(t.elapsed().as_secs_f64() * 1e3);
    }
    v.sort_by(f64::total_cmp);
    (v[v.len() / 2], o)
}
/// The phases of the last step, with equal names added up.
fn phases() -> String {
    let mut o: Vec<(String, f64)> = vec![];
    for (n, t) in tuned::laps() {
        match o.iter_mut().find(|x| x.0 == n) { Some(x) => x.1 += t, None => o.push((n, t)) }
    }
    o.iter().map(|x| format!("{} {:.1}", x.0, x.1)).collect::<Vec<_>>().join(", ")
}

fn main() {
    let cf = Config { p: facts::Params::SMALL, shapes: Shapes::SMALL, system: System::Real, cyclic: false, tower: true };
    let mut t: Vec<Entry> = table(&cf, &[]);
    let pay = t.iter_mut().find(|e| e.id == PAY).unwrap();
    pay.app = std::sync::Arc::new(circuits::standin::app(592, true));
    let r = from_table(&cf, t);
    println!("circuits: {}", r.e.iter().flatten().map(|e| e.name).collect::<Vec<_>>().join(" "));
    if std::env::var("SIZES").is_ok() { for e in r.e.iter().flatten() { let c = r.c[e.id].as_ref().unwrap(); println!("{} kb {} tb {} nnz {} {:?}", e.name, c.kb, c.tb, c.nnz(), c.comp().size()); } for ib in 4..7 { println!("{:?}", tuned::Union::all(&r.c, 1 << ib).unwrap().sizes()); } return; }
    let a = Anchor::default();
    let to = Target { anc: a, ring: &|_| None };
    let null = r.step(NULL, 0, &[], &(), &Coins::default()).unwrap();
    let make = |i: u64, kid: &Object, rank| { let x = values::h2d("v", &[&[i]]);
        Piece { obj: r.step(PAY, rank, &[kid], &(x, a.digest()), &Coins::default()).unwrap(), tree: Tree::leaf(x), anc: a.digest() } };
    let v: Vec<Piece> = (0..64).into_par_iter().map(|i| make(i, &null, 168)).collect();
    let (v, only): (Vec<&Piece>, _) = (v.iter().collect(), std::env::var("ONLY").ok());
    let objs: Vec<&Object> = v.iter().map(|p| &p.obj).collect();
    let mut roots = vec![];
    rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap().install(|| for on in [false, true] {
        if only.as_deref().is_some_and(|o| (o == "tuned") != on) { continue; }
        tuned::set(on);
        println!("{}", ["plain", "tuned"][on as usize]);
        let t = Tower::new(&r, cf.shapes, Coins::default());
        let decide = |o: &Object| median(21, || assert!(fold::decide(&r.c, r.format[o.id].unwrap(), &o.acc))).0;
        let parts = |n: &str, o: &Object| println!("  {n}: verify {:.2}, decide {:.2}, check {:.2}", median(21, || assert!(r.verify(o))).0, decide(o), median(21, || assert!(r.check(o))).0);
        parts("version", objs[0]);
        println!("  check of 64, keeping tables, each: {:.2}", median(5, || objs.iter().map(|a| r.check_keep(a)).collect::<Vec<_>>()).0 / 64.);
        let (ms, _) = median(7, || { tuned::laps(); make(99, objs[0], 172) });
        println!("  pay over a version: {ms:.1} ({})", phases());
        let (ms, w) = median(3, || { tuned::laps(); t.merge(WR, &v, vec![], &to, &[]).unwrap() });
        println!("  wr: {:.2} a child ({})", ms / 64., phases());
        let mut keep = vec![];
        for _ in 0..4 { let k: Vec<_> = objs.iter().map(|a| r.check_keep(a).unwrap()).collect(); tuned::laps(); let t0 = Instant::now();
            t.merge(WR, &v, k, &to, &[]).unwrap(); keep.push(t0.elapsed().as_secs_f64() * 1e3); }
        keep.sort_by(f64::total_cmp);
        println!("  wr with kept tables: {:.2} a child ({})", keep[1] / 64., phases());
        parts("wr", &w.obj);
        let want: Vec<Dg> = v.iter().map(|p| p.tree.root).collect();
        let (ms, c) = median(3, || { tuned::laps(); t.merge(WC, &[&w], vec![], &to, &want).unwrap() });
        println!("  wc: {ms:.0} ({})", phases());
        let (ms, d) = median(3, || { tuned::laps(); t.wrap(DN, None, &c).unwrap() });
        println!("  dn: {ms:.0} ({})", phases());
        let (ms, _) = median(3, || { tuned::laps(); t.merge(DR, &v[..1], vec![], &to, &[]).unwrap() });
        println!("  dr: {ms:.0} ({})", phases());
        let (ms, top) = median(3, || { tuned::laps(); t.top(&d).unwrap() });
        println!("  top: {ms:.0} ({})", phases());
        parts("top", &top.obj);
        let (ms, s) = median(3, || { tuned::laps(); t.wrap(SEAL, None, &top).unwrap() });
        println!("  seal: {ms:.0} ({})", phases());
        parts("seal", &s.obj);
        roots.push(prover::hash::plain(&[&w.obj.acc[..], &w.obj.proof, &c.obj.proof, &d.obj.proof].concat()));
    });
    if roots.len() == 2 { assert!(roots[0] == roots[1], "the kernels changed a proof"); println!("same bytes"); }
}
