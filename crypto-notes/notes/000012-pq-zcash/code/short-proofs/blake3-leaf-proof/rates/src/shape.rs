//! Proof shapes at a chosen rate, and a timing loop.
use prover::{circuit::*, prove::*, verify::*};
use std::time::Instant;

/// A shape with room for 2^nb hash calls, `rows` committed rows of four words a call, and first code of rate 2^-lr (lr
/// = 2 or 4).
/// Later codes have rate at most 1/16. Each level gets the least proof of work that reaches 128 bits.
pub fn shape(nb: usize, rows: usize, lanes: usize, lr: usize) -> Shape {
    let m0 = nb + 2;
    let lt = if lr == 2 { 7 } else { 6 };
    let mut lv = vec![Level { k: 6, d: m0 + lr - lt, t: 1 << lt, g: 28 }];
    let mut m = m0;
    while m > 9 {
        let k = if m - 9 == 5 { 5 } else { 4.min(m - 9).max(1) };
        m -= k;
        let last = m <= 9;
        lv.push(if last { Level { k, d: m + 2, t: 32, g: 28 } } else { Level { k, d: m - 1, t: 52, g: 28 } });
    }
    let mut s = Shape { nb, rows, lanes, zk: false, ns: 0, bin: 0, nfin: 1 << m, dom: 0, lv };
    assert!(s.bits() >= 128.);
    for l in 0..s.lv.len() {
        while s.lv[l].g > 0 {
            s.lv[l].g -= 1;
            if s.bits() < 128. {
                s.lv[l].g += 1;
                break;
            }
        }
    }
    s
}

pub struct Timing {
    pub witness: f64,
    pub total: f64,
    pub bytes: usize,
    pub circuit: Count,
    pub verifier: Count,
}

/// With PHASES set, the last run prints the milliseconds of each phase of the prover.
/// Least time in seconds over `runs` runs, after one warm-up, of witness generation and of witness generation plus
/// proving.
pub fn time(sh: &Shape, runs: usize, f: impl Fn(&mut Cx)) -> Timing {
    let mut c = Cx::new(Mode::Setup, sh);
    f(&mut c);
    assert!(c.ok);
    let circuit = c.n.clone();
    let ci = c.finish().1.unwrap();
    let (mut witness, mut total, mut out) = (f64::MAX, f64::MAX, None);
    for i in 0..=runs {
        let t = Instant::now();
        let mut c = Cx::new(Mode::Witness, sh);
        f(&mut c);
        let w = c.finish().0;
        let x = w.x;
        let tw = t.elapsed().as_secs_f64();
        let p = prove(&ci, &ci.vk, w, &[i as u64; 4], i == runs && std::env::var("PHASES").is_ok()).unwrap();
        let tt = t.elapsed().as_secs_f64();
        if i > 0 {
            witness = witness.min(tw);
            total = total.min(tt);
        }
        let (ok, n) = verify(&ci, &x, &p);
        assert!(ok);
        out = Some((p.len() * 8, n));
    }
    let (bytes, verifier) = out.unwrap();
    Timing { witness, total, bytes, circuit, verifier }
}

pub fn cpu() -> String {
    std::fs::read_to_string("/proc/cpuinfo")
        .unwrap()
        .lines()
        .find(|l| l.starts_with("model name"))
        .unwrap()
        .split(": ")
        .nth(1)
        .unwrap()
        .to_string()
}
