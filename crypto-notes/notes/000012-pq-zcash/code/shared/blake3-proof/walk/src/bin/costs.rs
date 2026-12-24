//! Call counts and toy forgery experiments. Times go to stderr.
use std::time::Instant; use walk::{hash::*, host::*, policy::*, walk::*};
fn pp(l: usize, h: usize, w: usize, g: usize) -> Params { Params { l, h, w, g, ty: TY_DIRECT } }
fn timed<T>(f: impl FnOnce() -> T) -> (T, u64, f64) { let t = Instant::now(); let (r, n) = count(f); (r, n, t.elapsed().as_secs_f64() * 1e3) }
fn main() { let mut r = Rng::new(77);
    println!("# single signer: l h w g | keygen calls | sign calls, mean of 64 | with cached labels | verify calls | bytes of RAM, root cache, full cache, signature | (q, bits)");
    for p in [pp(96, 4, 4, 12), pp(96, 4, 4, 0), pp(96, 3, 4, 12), pp(96, 2, 4, 12), pp(96, 6, 4, 12), pp(74, 4, 4, 12), pp(65, 0, 1, 0), pp(72, 0, 2, 0), pp(72, 0, 3, 0)] {
        let d = Device::new(&r.dg(), 0, &p); let mut ram = vec![[0; 2]; p.width()]; let mut c = Cache::new(&p, d.pid, false); let ((ak, token), kn, kt) = timed(|| d.keygen(&mut ram, |i, l| c.top[p.h][i] = l, |_, _, _| {})); c.finish();
        let k = Wallet { dev: d, cache: c, ak, token }; let ms: Vec<Dg> = (0..64).map(|_| r.dg()).collect();
        let (_, sn, st) = timed(|| for m in &ms { k.dev.sign(&ak, &token, m, &mut ram, |_, w| { std::hint::black_box(w); }); }); let (_, cn, _) = timed(|| for m in &ms { k.dev.sign_secrets(&ak, &token, m, |_, w| { std::hint::black_box(w); }); });
        let s = k.sign(&ms[0]); let (ok, vn, vt) = timed(|| (0..1000).all(|_| s.check(p.l, TY_DIRECT, &ak, &ms[0]))); assert!(ok);
        let qs: Vec<usize> = if p.h == 0 { vec![1, 2, 3, 4, 8] } else { vec![1 << 8, 1 << 10, 1 << 12, 1 << 13, 1 << 14, 1 << 16] };
        eprintln!("{} {} {} {}: keygen {:.0} ms, sign {:.2} ms, verify {:.1} us", p.l, p.h, p.w, p.g, kt, st / 64.0, vt);
        println!("{} {} {} {} | {} | {} | {} | {} | {} {} {} {} | {:?}", p.l, p.h, p.w, p.g, kn, sn / 64, cn / 64, vn / 1000, 16 * p.width(), 16 * p.insts(), 16 * p.insts() * p.inst_nodes(), Sig::wire_bytes(&p),
            qs.iter().map(|&q| (q, (-bound(&p, q, |_| true).log2() * 10.0).round() / 10.0)).collect::<Vec<_>>()); }
    println!("# meter on full-size digests, g = 12: l h w q period | bound bits | -log2 mean meter | min, median, max bits over n keys");
    for (p, q, t) in [(pp(96, 4, 4, 12), 4096, 1), (pp(96, 4, 4, 12), 16384, 1), (pp(96, 3, 4, 12), 1024, 1), (pp(96, 2, 6, 12), 2048, 3), (pp(96, 3, 5, 12), 2048, 3)] { let hid = |i: usize| t == 1 || (p.lp() - i) % t == t - 1;
        let n = if t == 1 { 200 } else { 40 }; let mut v: Vec<f64> = (0..n).map(|_| meter(&p, &(0..q).map(|_| r.dg()).collect::<Vec<_>>(), hid)).collect(); v.sort_by(|a, b| b.partial_cmp(a).unwrap());
        println!("{} {} {} {} {} | {:.1} | {:.1} | {:.1} {:.1} {:.1} (n={})", p.l, p.h, p.w, q, t, -bound(&p, q, hid).log2(), -(v.iter().sum::<f64>() / n as f64).log2(), -v[0].log2(), -v[n / 2].log2(), -v[n - 1].log2(), n); }
    println!("# toy forgeries (every hit assembled and verified): l h w g q | bound | mean meter | observed rate, hits/trials");
    for (p, q) in [(pp(9, 0, 1, 0), 1), (pp(9, 0, 2, 0), 3), (pp(12, 1, 2, 0), 12), (pp(12, 1, 3, 0), 32), (pp(11, 2, 2, 2), 32), (pp(16, 1, 2, 0), 40)] { let (keys, tr) = (400, 40_000); let (mut hits, mut mt) = (0u64, 0.0);
        for _ in 0..keys { let k = Wallet::new(&r.dg(), 0, &p, true); let (mut seen, mut ds) = (Seen::default(), vec![]);
            for i in 0..q { let m = [i as u64, 0, 0, 0]; let s = k.sign_cached(&m); let d = digest(&s.r, &k.ak, &m); seen.add(&p, &d, &s.rows); ds.push(d); } mt += meter(&p, &ds, |_| true);
            for t in 0..tr { if let Some(s) = seen.forge(&k.cache, &k.ak, &[t, 1, 1, 1], &[!0; 4]) { assert!(s.check(p.l, TY_DIRECT, &k.ak, &[!0; 4])); hits += 1; } } }
        println!("{} {} {} {} {} | {:.3e} | {:.3e} | {:.3e} {}/{}", p.l, p.h, p.w, p.g, q, bound(&p, q, |_| true), mt / keys as f64, hits as f64 / (keys * tr) as f64, hits, keys * tr); }
    println!("# certified one-time keys");
    for (le, w) in [(65, 1), (72, 2), (72, 3)] { let c = Cfg { l: 96, le, pol: 2, batch: 4 }; let ((mut b, ..), n, _) = timed(|| Batch::issue(&c, r.dg(), &Params { ty: TY_EXPOSED, ..pp(le, 0, w, 0) })); println!("batch of 81, le {} w {}: issue {} sign {}", le, w, n, count(|| b.sign(0, &Z)).1); }
}
