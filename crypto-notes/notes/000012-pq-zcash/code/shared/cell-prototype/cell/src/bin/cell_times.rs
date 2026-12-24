//! cell_times N: times of the cell design on N one-cell payments, as key, tab, median in ms. The payments are proved on all cores and the rest is timed on one.
use cell::{kit::*, ledger::*, objects::*, proofs::*, relation::*, tx::*}; use rayon::prelude::*; use stamp::Stamp; use std::time::Instant;
fn time<T>(n: usize, mut f: impl FnMut() -> T) -> (T, f64) { let mut o = f();
    let mut v: Vec<f64> = (0..n).map(|_| { let t = Instant::now(); o = f(); t.elapsed().as_secs_f64() * 1e3 }).collect(); v.sort_by(f64::total_cmp); (o, v[n / 2]) }
fn main() { let n: usize = std::env::args().nth(1).unwrap().parse().unwrap(); let r = Real::new(&Params::new(1, false), "ap", "10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1", stamp::Profile::Throughput);
    let mut w = World::new(&r, NfSet::default(), 1); let (a, b) = (Acct::new(r.sigs(), 1, 1, 1), Acct::new(r.sigs(), 2, 1, 1)); let h = w.mint(&vec![(&a, 1_000_000); 2 * n]);
    let (tx, x): (Vec<Tx>, Vec<Wit>) = h.chunks(2).map(|h| { let mut d = w.draft(X::default(), &[(&a, Some(h[0]), &a, 500_000), (&a, Some(h[1]), &b, 1_500_000)]); let x = w.make(&mut d, &[(0, 1, vec![(&a, vec![0])])]).pop().unwrap(); (d.tx, x) }).unzip();
    let st: Vec<St> = x.par_iter().map(|x| r.prove(x, &[1; 4]).unwrap()).collect(); let v: Vec<Stamp> = st.iter().map(|s| r.dec(s).unwrap()).collect(); let (t, tip) = (&r.t, w.c.tip());
    let one = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap(); let show = |k: &str, ms: f64| println!("cell_{k}\t{ms:.2}");
    show("pay_new", one.install(|| time(15, || r.prove(&x[0], &[2; 4])).1)); let check = one.install(|| time(101, || r.verify(&st[0].bytes, &st[0].active)).1); show("check_one", check);
    for k in [1, 64, 512, 1536].into_iter().filter(|k| *k <= n) { let reps = if k > 512 { 1 } else { 3 };
        let s = one.install(|| if k == 1 { let (s, ms) = time(7, || t.finalize(&v[0], false).unwrap()); show("block1", ms); s } else {
            let (wide, ms) = time(reps, || v[..k].chunks(64).map(|c| t.aggregate(c.to_vec()).unwrap()).collect::<Vec<_>>()); show(&format!("each{k}"), check + ms / k as f64);
            let (s, ms) = time(3, || t.finalize(&t.aggregate(wide.clone()).unwrap(), false).unwrap()); show(&format!("last{k}"), ms); s });
        let s = cell::proofs::st(&s); let b = w.c.assemble(&r, vec![], [5; 4], &tx[..k], &[s.clone()], 1).unwrap(); let c = &mut w.c;
        let mut ms: Vec<f64> = (0..9).map(|_| { let t = Instant::now(); one.install(|| c.apply(&r, &b)).unwrap(); let e = t.elapsed().as_secs_f64() * 1e3; c.rewind(tip); e }).collect(); ms.sort_by(f64::total_cmp);
        show(&format!("check_block{k}"), ms[4]); } }
