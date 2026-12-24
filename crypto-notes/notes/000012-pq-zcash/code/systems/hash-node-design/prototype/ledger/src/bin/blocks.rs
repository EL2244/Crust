//! blocks N..: real payments of two new notes each. For blocks of each size, the times on one core of relay, merging, sealing and the validator's check (medians, ms).
use circuits::registry::*; use delivery::{Dk, L34}; use ledger::{body::*, chain::*, pool::*, prove::*, world::*, *}; use rayon::prelude::*; use std::time::Instant; use step::System;
fn median(n: usize, mut f: impl FnMut() -> f64) -> f64 { let mut v: Vec<f64> = (0..n).map(|_| f()).collect(); v.sort_by(f64::total_cmp); v[n / 2] }
fn ms<T>(f: impl FnOnce() -> T) -> (f64, T) { let t = Instant::now(); let o = f(); (t.elapsed().as_secs_f64() * 1e3, o) }
fn usage() -> ! { eprintln!("usage: blocks N.."); std::process::exit(2) }
fn main() { let sizes: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap_or_else(|_| usage())).collect(); let n = *sizes.iter().max().unwrap_or_else(|| usage());
    let r = Rules::specified(Params::SMALL, L34::CT); let cf = config(&r, System::Real, Shapes::SMALL); let mut w = World::<L34>::new(r, cf, Box::leak(Box::new(build(&cf))), 1);
    let (a, b) = (w.user(1), w.user(1)); w.mint(&vec![(a, 0, 5000); 2 * n]); w.settle(); while w.c.next() % 64 != 0 { w.idle(1); } let to = [w.payee(b, 6000)];
    let make = |i: usize| { let (t0, p) = ms(|| w.users[a].w.build(&w.c, &[0], Some(w.users[a].w.notes[2 * i..2 * i + 2].to_vec()), &to, X::default(), vec![], 1, &[i as u64; 4]).unwrap());
        let mut ap = Approved::default(); let t1 = ms(|| w.approve(&p, 0, a, &[a], &mut ap).unwrap()).0; let (h, x) = draw(&w.c, &p).unwrap(); let (tx, view) = (p.version(&w.cf.p, x, 0, &[]), w.view(a, h));
        let (t2, held) = ms(|| w.pv.pay(&p.opened(), &ap.masks, None, &view.draw(&tx)).unwrap()); (release(tx, h, &held), [t0, t1, t2]) };
    let v: Vec<Version> = (0..n).into_par_iter().map(|i| make(i).0).collect();
    rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap().install(|| { let t: Vec<_> = (0..21).map(|i| make(i % n).1).collect();
        for (j, k) in ["build", "device_approve", "pay"].iter().enumerate() { let mut i = 0; println!("{k}\t{:.1}", median(21, || { i += 1; t[i - 1][j] })); }
        println!("body_bytes\t{}\nversion_object_bytes\t{}", v[0].tx.body().len(), v[0].object.len());
        let mut pool = Pool::default(); let (t, ids) = ms(|| v.iter().map(|x| pool.admit(w.reg, &w.c, x.clone(), false).unwrap()).collect::<Vec<_>>()); println!("admit_version\t{:.2}", t / n as f64);
        let mut scan = World::<L34>::restore(&w.users[b].dev, 1, &[]); scan.scan(&w.c); let h = w.c.rules.anchors(w.c.next())[0];
        for &k in &sizes { let (tw, reps) = (w.tower(), if k > 64 { 1 } else { 3 }); let mut d = None; pool.descend(&tw, &w.c, &ids[..k.min(64)], h, 253);
            let merge = median(reps, || { let (t, x) = ms(|| pool.descend(&tw, &w.c, &ids[..k], h, 253).unwrap().0); d = Some(x); t }); let d = d.unwrap(); let seal = median(3, || ms(|| tw.seal(&d).unwrap()).0);
            let blk = w.c.finish(Block { txs: ids[..k].iter().map(|i| pool.versions[i].v.tx.clone()).collect(), stamps: vec![Stamp { h, object: tw.seal(&d).unwrap().obj.encode() }], ..Default::default() });
            let raw: Vec<Vec<u8>> = blk.txs.iter().map(|t| t.encode()).collect(); let mut c = w.c.clone();
            let check = median(21, || { let t = ms(|| c.apply(w.reg, &blk).unwrap()).0; c.pop(); t }); let parse = median(11, || ms(|| raw.iter().for_each(|x| { Tx::parse(x, L34::CT).unwrap(); })).0);
            println!("block_{k}_to_shape_d\t{merge:.0}\nblock_{k}_top_and_seal\t{seal:.0}\nblock_{k}_per_payment\t{:.1}\nblock_{k}_check\t{check:.1}\nblock_{k}_parse\t{parse:.1}\nblock_{k}_stamp_bytes\t{}", (merge + seal) / k as f64, blk.stamps[0].object.len());
            if k == n { c.apply(w.reg, &blk).unwrap(); println!("scan_per_cell\t{:.3}", ms(|| scan.scan(&c)).0 / k as f64); assert_eq!(scan.balance(), 6000 * k as u64); } } }); }
