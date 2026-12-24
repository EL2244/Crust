//! Prints the size of a shape's circuit and proof, and optionally times the prover.
use pin::{cx::*, matrix::*, prove::*, rec::*, verify::*};
use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    assert!(a.len() >= 5, "usage: count SHAPE INPUTS APP REPS [m]");
    let s = Shape::parse(&a[1]);
    let ell: usize = a[2].parse().unwrap();
    let napp = a[3].parse().unwrap();
    let reps: usize = a[4].parse().unwrap();
    println!(
        "shape {} k {} K {} n {} (2^{:.2}) leafB {} encMiB {} bits {:?} nc {} dm {} npad {} bytes {} Mbit {:.2}",
        a[1],
        s.k(),
        s.kk(),
        s.per() * s.t,
        ((s.per() * s.t) as f64).log2(),
        8 * (9 + s.nk()),
        s.per() * s.t * 8 * (9 + s.nk()) >> 20,
        s.bits(),
        s.nc(),
        s.dm(),
        s.npad(),
        4 * plen(&s),
        (s.w * s.k() * 32) as f64 / 1e6
    );
    let y = Sys::with(&s, ell, napp, a.len() < 6);
    let c = &y.pk.ci[1];
    println!(
        "rec circuit{}: calls {}/{} words {}/{} gates {} products {} long {} forms {} atoms {} shapes {} types {}",
        if a.len() < 6 { "" } else { ", merging only" },
        c.used,
        s.ni,
        c.words,
        s.cap(),
        c.ng,
        c.ent.len(),
        offs(c).1,
        c.forms.len(),
        c.atoms.len(),
        c.shp.len(),
        c.types.len()
    );
    for w in y.cnt.parts.windows(2) {
        print!("{}:{}h/{}m/{}w ", w[0].0, w[1].1 - w[0].1, w[1].2 - w[0].2, w[1].3 - w[0].3);
    }
    println!();
    if reps == 0 {
        return;
    }
    let show = |n: &str, tw: f64, o: &Out| {
        let mut m: Vec<(&str, f64)> = vec![];
        for x in &o.times {
            if let Some(e) = m.iter_mut().find(|e| e.0 == x.0) { e.1 += x.1 } else { m.push(*x) }
        }
        println!(
            "{} total {:.0} ms: witness+deferral {:.1} {}",
            n,
            tw + m.iter().map(|x| x.1).sum::<f64>(),
            tw,
            m.iter().map(|x| format!("{} {:.1}", x.0, x.1)).collect::<Vec<_>>().join(", ")
        );
    };
    let mut o = None;
    for r in 0..2 {
        let t = Instant::now();
        let co = Coins::new(&s, &[1, r, 0, 0]);
        let w = y.appw(&[1, 2, 3], &[4, 5, r], &co);
        let tw = t.elapsed().as_secs_f64() * 1e3;
        let (b, out) = y.fin(0, w, &co, &Opt::default());
        show("leaf", tw, &out);
        o = Some(b);
    }
    let mut o = o.unwrap();
    let ck = |o: &Obj| {
        let t = Instant::now();
        let r = y.check(o);
        println!(
            "  check {} {} {:.2} ms: calls {} products {} lane(native K-mults) {}",
            r.0,
            r.1,
            t.elapsed().as_secs_f64() * 1e3,
            r.2.hash,
            r.2.mul,
            r.2.lane
        );
    };
    ck(&o);
    if ell == 0 {
        return;
    }
    let mut prev = y.leaf(&[7], &[8], &[9; 4]);
    for r in 0..reps {
        let t = Instant::now();
        let co = Coins::new(&s, &[2, r as u64, 0, 0]);
        let w = y.recw(&[&o, &prev][..ell], &co).0;
        assert!(w.ok);
        let tw = t.elapsed().as_secs_f64() * 1e3;
        let (b, out) = y.fin(1, w, &co, &Opt::default());
        show("rerand", tw, &out);
        prev = o;
        o = b;
        ck(&o);
    }
}
