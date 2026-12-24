// one_row 65|87 variant parities shape fill reps : one signature row proved alone
use prover::{circuit::*, hash::*, prove::*, verify::*}; use mldsa::{native, *}; use std::{sync::Arc, time::Instant};
fn main() { let a: Vec<String> = std::env::args().collect(); let u = |i: usize| a[i].parse::<usize>().unwrap(); let (s, var, sh, reps) = (if u(1) == 65 { native::S65 } else { native::S87 }, u(2), Shape::parse(&a[4]), u(6));
    let mut g = Gad::new(s, var, u(3) == 1); g.r.place(&sh); let r = &g.r; let hs = g.hashed();
    println!("words {} rows {} blocks {} s {} nodes {} leaves {} key words {} {:?}", r.io.len(), r.rows.len(), r.nblk, r.s, r.nodes.len(), r.lf.len(), hs.len(), g.parts);
    println!("{:?}", r.stats()); let (pk, sk) = if g.shared() { native::keygen(&s, &[7; 32], Some(&RHO0)) } else { stock::keygen(&s, &[7; 32]) }; let m = [1u64, 2, 3, 4]; let mb: Vec<u8> = m.iter().flat_map(|x| x.to_le_bytes()).collect();
    let sig = stock::sign(&s, &sk, &[9; 32], CTX, &mb); assert!(stock::verify(&s, &pk, CTX, &mb, &sig)); let k = native::key(&s, &pk); let mut w0 = g.blank(); g.put_key(&mut w0, &k);
    let wit = || g.wit(&w0, &k, &m, &native::sig_decode(&s, &sig).unwrap()).unwrap(); let t = Instant::now(); let mut w = wit(); let t1 = t.elapsed(); assert!(r.run(&mut w).1); println!("valid; inputs {:?} run {:?}", t1, t.elapsed() - t1); if reps == 0 { return; }
    let rg = Arc::new(r.clone()); let cir = |c: &mut Cx| { let kv = c.region(&rg, &wit()); let mut s = c.cd(&[1; 4]); for (i, x) in [&hs[..], &[9, 10, 11, 12, 15]].concat().chunks(8).enumerate() { s = c.hw(tweak(T_APP, 1, 0, i as u64), &s.iter().cloned().chain(x.iter().map(|j| kv[*j as usize].clone())).collect::<Vec<_>>()); }
        for i in 0..u(5) { s = c.hw(tweak(T_APP, 2, 0, i as u64), &s); } c.publish(&s); };
    let mut c = Cx::new(Mode::Setup, &sh); cir(&mut c); let ci = c.finish().1.unwrap(); let (mut sum, mut bv) = (0., 1e9f64);
    for it in 0..=reps { let t = Instant::now(); let mut c = Cx::new(Mode::Witness, &sh); cir(&mut c); let w = c.finish().0; let x = w.x; let p = prove(&ci, &ci.vk, w, &[it as u64; 4], it == reps).unwrap(); if it > 0 { sum += t.elapsed().as_secs_f64() / reps as f64; }
        let t = Instant::now(); let (ok, cn) = verify(&ci, &x, &p); bv = bv.min(t.elapsed().as_secs_f64()); assert!(ok);
        if it == reps { println!("bits {:.2} prove {:.0} ms verify {:.1} ms bytes {} {:?}", sh.bits(), sum * 1e3, bv * 1e3, p.len() * 8, cn); } } }
