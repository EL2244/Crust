//! Merges and re-proves in a two-input system, and optionally tries wrong statements and cheating inputs.
use pin::{cx::*, prove::*, rec::*, verify::*};
use std::collections::BTreeSet;
use std::time::Instant;
extern "C" {
    fn clock() -> i64;
}
/// processor time of the process in ms
fn cpu() -> f64 {
    unsafe { clock() as f64 / 1e3 }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    assert!(a.len() >= 3, "usage: merge SHAPE REPS [t]");
    let s = Shape::parse(&a[1]);
    let reps: u64 = a[2].parse().unwrap();
    let y = Sys::new(&s, 2, 0);
    let c = &y.pk.ci[1];
    println!(
        "shape {} calls {}/{} words {}/{} bytes {} bits {:?}",
        a[1],
        c.used,
        s.ni,
        c.words,
        s.cap(),
        4 * plen(&s),
        s.bits()
    );
    let step = |n: &str, ch: &[&Obj], keep: bool, sd: u64| {
        let u = cpu();
        let co = Coins::new(&s, &[sd, 5, 0, 0]);
        let w = if keep { y.keepw(ch, &co) } else { y.recw(ch, &co).0 };
        assert!(w.ok);
        let o = y.fin(1, w, &co, &Opt::default()).0;
        let u = cpu() - u;
        let t = Instant::now();
        let r = y.check(&o);
        eprintln!("{}: {:.0} core-ms, check {:.1} ms", n, u, t.elapsed().as_secs_f64() * 1e3);
        println!("{}: check {}, statement kept {}", n, r.0, o.x == ch[0].x);
        assert!(r.0);
        o
    };
    let (l0, l1) = (y.leaf(&[1], &[2], &[1; 4]), y.leaf(&[5], &[3], &[2; 4]));
    let r0 = step("reprove the first leaf", &[&l0, &l0], true, 1);
    let r1 = step("reprove the second leaf", &[&l1, &l1], true, 2);
    let mut m = step("merge reproved", &[&r0, &r1], false, 3);
    for i in 0..reps {
        let k = step("reprove merged", &[&m, &m], true, 10 + 2 * i);
        m = step("merge again", &[&k, &r1], false, 11 + 2 * i);
    }
    if a.len() > 3 {
        let co = Coins::new(&s, &[77; 4]);
        for (n, keep, x) in [
            ("keep, claims second statement", true, r1.x),
            ("keep, claims merged statement", true, y.recw(&[&r0, &r1], &co).0.x),
            ("merge, claims first statement", false, r0.x),
            ("keep, claims junk", true, [9; 8]),
        ] {
            let mut w = if keep { y.keepw(&[&r0, &r1], &co) } else { y.recw(&[&r0, &r1], &co).0 };
            w.x = x;
            let r = y.check(&y.fin(1, w, &co, &Opt::default()).0);
            println!("{}: check {} ({})", n, r.0, r.1);
        }
        for ct in 1..7 {
            let p = y.fin(0, y.appw(&[1], &[2], &co), &co, &Opt { cheat: ct, ..Default::default() }).0;
            let rp = y.check(&p);
            for (n, ch) in [("both", [&p, &p]), ("first", [&p, &r1])] {
                let w = y.keepw(&ch, &co);
                let ok = w.ok;
                let r = y.check(&y.fin(1, w, &co, &Opt::default()).0);
                println!(
                    "cheat {} child {} ({}); keep with bad {}: builder {} check {} ({})",
                    ct, rp.0, rp.1, n, ok, r.0, r.1
                );
            }
        }
        let sh = |p: &Obj, o: &Obj| -> BTreeSet<(u32, u32)> {
            p.pf.chunks(2)
                .filter(|w| w.len() == 2 && w[0] > 65535 && o.pf.windows(2).any(|v| v == *w))
                .map(|w| (w[0], w[1]))
                .collect()
        };
        println!(
            "shared strings: child/output {} {}; unrelated {} {} {}",
            sh(&r0, &l0).len(),
            sh(&r1, &l1).len(),
            sh(&r0, &l1).len(),
            sh(&r1, &l0).len(),
            sh(&l0, &l1).len()
        );
        let ls: Vec<Obj> = (0..6).map(|i| y.leaf(&[100 + i], &[200 + i], &[300 + i; 4])).collect();
        let mut v = vec![];
        for i in 0..6 {
            for j in 0..i {
                v.push(sh(&ls[i], &ls[j]).len());
            }
        }
        println!("shared strings between independent base proofs {:?}", v);
    }
}
