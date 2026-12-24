//! Fits a proof shape to a circuit, proves it and prints one row. Also used by ../../flat-evolving-tags/circuits.
use prover::{circuit::*, prove::prove, verify::verify};
use std::{panic, time::Instant};
/// The least shape of the prover's usual family (two levels, about 18 bits of grinding each) that holds the circuit,
/// with round error 2^-128.
fn fit(f: &dyn Fn(&mut Cx), calls: usize) -> (String, Circuit) {
    panic::set_hook(Box::new(|_| ()));
    let mut nf = (calls + 65 + 15) / 16 * 4;
    loop {
        let nb = if nf <= 256 {
            10
        } else if nf <= 512 {
            11
        } else {
            12
        };
        assert!(nf <= 1024, "circuit too large");
        for rows in 49..=53 {
            let s = |t0, t1| format!("{nb},{rows},1,1,8,0,{nf},6,{},{t0},18,4,{},{t1},19", nb + 1, 12 + nb / 12);
            let t0 = (20..=64).find(|&t| Shape::parse(&s(t, 60)).bits() >= 128.).unwrap();
            let s = (15..60).map(|t| s(t0, t)).find(|s| Shape::parse(s).bits() >= 128.).unwrap();
            if let Ok(ci) = panic::catch_unwind(panic::AssertUnwindSafe(|| {
                let mut c = Cx::new(Mode::Setup, &Shape::parse(&s));
                f(&mut c);
                c.finish().1.unwrap()
            })) {
                let _ = panic::take_hook();
                return (s, ci);
            }
        }
        nf += 4;
    }
}
/// Mean time of 20 proofs after one warm-up (witness, grinding and self-check included), largest proof, fastest
/// verification.
pub fn row(name: &str, f: &dyn Fn(&mut Cx)) {
    let mut c = Cx::native();
    f(&mut c);
    assert!(c.ok);
    let n = c.n.clone();
    let (s, ci) = fit(f, n.hash);
    let (mut tp, mut tv, mut len, mut vc) = (0., 1e9f64, 0, 0);
    for i in 0..21 {
        let t = Instant::now();
        let mut c = Cx::new(Mode::Witness, &ci.sh);
        f(&mut c);
        let w = c.finish().0;
        let x = w.x;
        let p = prove(&ci, &ci.vk, w, &[i, 1, 2, 3], false).unwrap();
        if i > 0 {
            tp += t.elapsed().as_secs_f64() / 20.;
        }
        let t = Instant::now();
        let (ok, k) = verify(&ci, &x, &p);
        tv = tv.min(t.elapsed().as_secs_f64());
        assert!(ok);
        len = len.max(8 * p.len());
        vc = k.hash;
        if i == 0 {
            let mut y = x;
            y[1] ^= 1;
            assert!(!verify(&ci, &y, &p).0);
        }
    }
    println!(
        "{name}: calls {} products {} dots {} adders {} | shape {s} bits {:.1} | prove {:.0} ms, {len} bytes, verify {:.1} ms, verifier calls {vc}",
        n.hash,
        n.mul,
        n.dot,
        n.alu,
        ci.sh.bits(),
        tp * 1e3,
        tv * 1e3
    );
}
