use native_seal::{circuit::*, oracle::*, leaf::*, leaf_prove::*, seal::*};
use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 3 {
        eprintln!("usage: single SHAPE GRIND");
        std::process::exit(2)
    }
    let (sh, pa) = (shape(&a[1]), par(&a[2]));
    let n = (1 << sh.nb) - sh.zb() - 1;
    let mut c = Cx::new(Mode::Setup, &sh);
    demo(&mut c, n, 1);
    eprintln!("{:?}", c.n);
    let ci = c.finish().1.unwrap();
    let (mut bp, mut bv, mut bd, mut bw) = (1e9f64, 1e9f64, 1e9f64, 1e9f64);
    let (mut sp, mut xp) = (0f64, 0f64);
    for it in 0..6 {
        let t = Instant::now();
        let mut c = Cx::new(Mode::Witness, &sh);
        demo(&mut c, n, 7 + it);
        let w = c.finish().0;
        let x = w.x;
        let (s, b) = prove_leaf(&ci, &pa, w, &[it, 2, 3, 4], 0, it >= 4);
        let e = t.elapsed().as_secs_f64();
        bp = bp.min(e);
        (sp, xp) = (sp + e / 6., xp.max(e));
        let t = Instant::now();
        let (ok, cn) = relay(&ci, &pa, &x, &s, &b, &[it]);
        bv = bv.min(t.elapsed().as_secs_f64());
        for _ in 0..10 {
            let t = Instant::now();
            assert!(relay(&ci, &pa, &x, &s, &b, &[it]).0);
            bv = bv.min(t.elapsed().as_secs_f64());
        }
        let pt = point(&sh, &mut G::new(&[1]));
        for _ in 0..20 {
            let t = Instant::now();
            let r = derive(&ci, &pa, &x, &s).unwrap();
            bd = bd.min(t.elapsed().as_secs_f64());
            let t = Instant::now();
            std::hint::black_box(weights(&sh, &r, &pt).1);
            bw = bw.min(t.elapsed().as_secs_f64());
        }
        if it == 5 {
            println!("n {} ok {} stub {} body {} {:?}", n, ok, pa.stub_bytes(32), b.len() * 8, cn);
            eprintln!(
                "time: prove {:.0} ms (mean of 6; {:.0} to {:.0}), relay {:.2} ms, derive {:.0} us, weights {:.0} us, peak {:.0} MB",
                sp * 1e3,
                bp * 1e3,
                xp * 1e3,
                bv * 1e3,
                bd * 1e6,
                bw * 1e6,
                peak_mb()
            );
        }
        assert!(ok);
    }
}
