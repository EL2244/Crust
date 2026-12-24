//! Counts for uncoded and coded profiles, bits left after repeated openings, and measured forgery rates on toy sizes against the formulas.
use ladder::{forge::*, hash::*, profile::*};
fn main() { let (w, cd) = (Params::uncoded, Params::coded); let rep = |a: &[u32], x: u32, n: usize| { let mut v = a.to_vec(); v.extend(vec![x; n]); v };
 if std::env::args().nth(1).as_deref() == Some("dump") { // one ladder per profile for the C check
  for (f, g) in [w(), cd()] { let p = Params::new(&[2, 2], f, g, 3, 89, 8); let d = Device::new(&[1, 2, 3, 4], 0, &p); let a = xof(tw(T_KDF, 1, 0), &[1, 2, 3, 4], &cat(&p.id(), &Z)); println!("{:?} {} {:?}", &a[..4], d.pid, d.gen().2); } return; }
 let sets: Vec<(&str, f64, Vec<u32>, (Vec<usize>, u32), usize, usize, u32)> = vec![
  ("uncoded", 64., rep(&[9],5,11), w(), 3,89,8), ("coded", 64., rep(&[10],5,10), cd(), 4,75,8), ("coded", 64., rep(&[10],5,10), cd(), 4,92,10),
  ("coded", 24., vec![10,7,7], cd(), 4,76,8), ("coded", 32., vec![10,7,7,6], cd(), 4,80,8), ("coded", 40., rep(&[10],6,5), cd(), 4,76,8)];
 println!("profile, log2 q|heights|w,L,g0|rows|one-key cover bits at q,2q,4q,8q,16q|setup|sign mean/p99/max|bytes|cache B");
 for (n, lq, hs, (f, g), bw, lp, g0) in sets { let p = Params::new(&hs, f, g, bw, lp, g0); let mut r = Rng::new(1); let sk = r.dg(); let (k, gen) = count(|| Key::new(&sk, &p)); let (mut c, mut by) = (vec![], 0); let nn = 400;
  for i in 0..nn { let m = r.dg(); let (s, x) = count(|| Device::new(&sk, 0, &p).run(&k.ak, &k.tau, &m, Opt::default()).unwrap()); c.push(x); by = s.len(); if i < 20 { assert!(verify(&p, &k.ak, &m, &k.finish(&m, &s, None))); } }
  c.sort(); println!("{n} {lq}|{:?}|{bw},{lp},{g0}|{}|{:?}|{gen}|{}/{}/{}|{by}|{}", hs, p.rows(), (0..5).map(|i| -pbar(&p, lq + i as f64).ceil() as i32).collect::<Vec<_>>(), c.iter().sum::<u64>() / nn, c[nn as usize * 99 / 100 - 1], c[nn as usize - 1], 16 << hs[0]); }
 for (n, (f, g)) in [("uncoded", w()), ("coded", cd())] { let p = Params::new(&[2], f, g, 3, 89, 8); println!("{n} bits after r=1..8 uses {:?}", (1..9).map(|r| (-link_after(&p, r) * 10.).round() / 10.).collect::<Vec<_>>()); }
 println!("toy grafts: profile, faults, formula, mean exact p over keys, measured rate of covered patterns");
 for (f, g) in [(vec![1; 7], 1), (vec![2, 2, 2], 2), (vec![1, 2, 4, 1], 0), (vec![2, 4, 4], 0)] { let p = Params::new(&[2, 2], f, g, 1, 4, 0); for fl in 0..4 { if fl == 0 && p.link_sec() > 17. { continue; } let (mut e, mut hit, mut z) = (0., 0u64, 0.); let (nk, tr) = (400, 1u64 << 14);
   for s in 0..nk { let mut r = Rng::new(s); let k = Key::new(&r.dg(), &p); let m = r.dg(); let mut v = View::default(); let g = k.sign(&m); v.add(&p, &k.ak, &m, &g); let at = index(&p, &digest(&g.r, &k.ak, &m)) >> 2;
    for i in 0..fl { v.add(&p, &k.ak, &m, &k.sign_opt(&m, Opt { fault: Some((1, i + 1)), ..Default::default() })); } let x = v.p_link(&p, 0, at); e += x; z += x * tr as f64; let m2 = r.dg();
    v.graft(&p, &k.ak, &m2, 0, at, &mut r, tr, |y| { hit += v.cover(&p, 0, at, y, Skip::None).is_some() as u64; None });
    if let Some((s, _)) = v.graft(&p, &k.ak, &m2, 0, at, &mut r, 256, |y| v.cover(&p, 0, at, y, Skip::None)) { assert!(verify(&p, &k.ak, &m2, &s)); } }
   println!("{:?} g{} f{fl}: {:.3e} {:.3e} {:.3e} (hits {hit}, expected {z:.0})", p.prof, p.g, link_after(&p, fl as usize + 1).exp2(), e / nk as f64, hit as f64 / (nk * tr) as f64); } }
 println!("toy bottoms: H,w,lp,g0,q: bound, mean exact, max over keys, measured verified forgeries");
 for (hs, bw, lp, g0, lq) in [([2, 2], 1, 8, 0, 4), ([2, 2], 2, 8, 0, 6), ([2, 2], 2, 12, 1, 7), ([1, 2], 3, 8, 0, 6), ([1, 1], 3, 12, 0, 7), ([3, 3], 2, 6, 1, 5)] { let p = Params::new(&hs, vec![2; 8], 0, bw, lp, g0); let (mut e, mut mx, mut hit) = (0., 0f64, 0u64); let (nk, tr) = (300, 1u64 << 13);
   for s in 0..nk { let mut r = Rng::new(s); let k = Key::new(&r.dg(), &p); let mut v = View::default(); for _ in 0..1 << lq { let m = r.dg(); v.add(&p, &k.ak, &m, &k.sign(&m)); } let x = v.p_bot(&p); e += x; mx = mx.max(x); let m = r.dg();
    for _ in 0..tr { if let Some(s) = v.try_bot(&p, &k.ak, &m, &r.dg(), 99) { hit += verify(&p, &k.ak, &m, &s) as u64; } } }
   println!("{hs:?},{bw},{lp},{g0},2^{lq}: {:.3e} {:.3e} {mx:.3e} {:.3e} (hits {hit})", pbar(&p, lq as f64).exp2(), e / nk as f64, hit as f64 / (nk * tr) as f64); }
}
