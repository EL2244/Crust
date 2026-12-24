//! bench cells [RUNS] | merges [RUNS] | certificate SCHEMES [RUNS]: medians of runs taken in turn.
use hidden::{approval::WRAP, lineup::*, merge::Proof, system::*, wallet::*, Z};
use std::time::Instant;

fn timed<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t = Instant::now();
    (f(), t.elapsed().as_secs_f64() * 1e3)
}
fn median(v: &[f64]) -> f64 {
    let mut v = v.to_vec();
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}
fn peak_mb() -> u64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    s.lines().find(|l| l.starts_with("VmHWM")).unwrap().split_whitespace().nth(1).unwrap().parse::<u64>().unwrap() / 1000
}

fn cells(runs: usize) {
    let fs: Vec<Cell> = NAMES.iter().map(|n| cell(n)).collect();
    let jobs: Vec<_> = fs.iter().zip(NAMES).flat_map(|(f, n)| payments(f).into_iter().map(move |(k, w)| (n, f, k, w))).collect();
    let mut t = vec![[vec![], vec![], vec![]]; jobs.len()];
    for run in 0..=runs {
        for ((_, f, k, w), t) in jobs.iter().zip(&mut t) {
            let (p, a) = timed(|| f.prove(*k, w, &Z).unwrap());
            let (ok, b) = timed(|| f.verify(&p).0);
            assert!(ok);
            if run > 0 {
                t.iter_mut().zip([a, b, 8. * p.words.len() as f64]).for_each(|(t, x)| t.push(x));
            }
        }
    }
    let base = |n: &str, i: usize| median(&t[jobs.iter().position(|j| j.0 == if n.ends_with("fast") { "one-fast" } else { "one" }).unwrap()][i]);
    println!("cell, member, proving ms and ratio, verifying ms and ratio, mean bytes");
    for ((n, _, k, _), t) in jobs.iter().zip(&t) {
        let (a, b) = (median(&t[0]), median(&t[1]));
        println!("{n} {k} {a:.0} x{:.2} {b:.2} x{:.2} {:.0}", a / base(n, 0), b / base(n, 1), t[2].iter().sum::<f64>() / runs as f64);
    }
}

fn merges(runs: usize) {
    let setup = |n: &'static str| {
        let f = cell(n);
        let p: Vec<Proof> = payments(&f).iter().cycle().take(16).map(|(k, w)| f.prove(*k, w, &Z).unwrap()).collect();
        (n, f.merges(16, &shape(&format!("merge-{n}"))), p)
    };
    let jobs: Vec<_> = NAMES[..7].iter().map(|n| setup(n)).collect();
    let mut t = vec![[vec![], vec![], vec![]]; jobs.len()];
    for run in 0..=runs {
        for ((_, (r, id, _), p), t) in jobs.iter().zip(&mut t) {
            let ch: Vec<&Proof> = p.iter().cycle().skip(run).take(16).collect();
            let (m, a) = timed(|| r.merge(*id, &ch).unwrap());
            let (ok, b) = timed(|| r.verify(*id, &m, 1));
            assert!(ok);
            if run > 0 {
                t.iter_mut().zip([a, b, 8. * (m.words.len() + m.acc.len()) as f64]).for_each(|(t, x)| t.push(x));
            }
        }
    }
    println!("16-to-1 merge of, proving ms and ratio, verifying ms and ratio, bytes");
    for ((n, ..), u) in jobs.iter().zip(&t) {
        let [a, b, c] = [0, 1, 2].map(|i| median(&u[i]));
        println!("{n} {a:.0} x{:.2} {b:.1} x{:.2} {c:.0}", a / median(&t[0][0]), b / median(&t[0][1]));
    }
}

fn certificates(schemes: usize, runs: usize) {
    let (s, a) = (&smalls()[schemes - 1], Account::new(2, 0, true, 15, 15));
    let mut t = vec![vec![]; 6];
    for run in 0..runs {
        let mut w = one_cell(run as u64, &a);
        w.a[0].e = 1;
        let m = message_of(&w, 0);
        let offered = a.approve(0..15, &m);
        let (rows, t0) = timed(|| a.choose(&m, offered));
        let x = approvals(&w, [rows, vec![]]);
        let (p, t1) = timed(|| s.prove(&x).unwrap());
        let (q, t2) = timed(|| s.reg.merge(WRAP, &[&p]).unwrap());
        let bytes = 8 * (q.words.len() + q.acc.len());
        let t3 = timed(|| s.check(&x.statement(), q).unwrap()).1;
        t.iter_mut().zip([t0, t1, t2, t3, t0 + t1 + t2 + t3, bytes as f64]).for_each(|(t, x)| t.push(x));
    }
    let (m, all): (Vec<f64>, _) = (t.iter().map(|v| median(v)).collect(), &t[4]);
    println!("certificate, {schemes} scheme(s), 15 of 15: testing signatures {:.0} ms, approval proof {:.0}, wrap {:.0}, check and accumulation {:.0}", m[0], m[1], m[2], m[3]);
    println!("  total {:.0} ms, least {:.0}, most {:.0}; bytes {:.0}; peak memory {} MB", m[4], all.iter().cloned().fold(1e9, f64::min), all.iter().cloned().fold(0., f64::max), m[5], peak_mb());
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n = |i: usize, d: usize| a.get(i).map_or(d, |x| x.parse().unwrap());
    match &a[1][..] {
        "cells" => cells(n(2, 41)),
        "merges" => merges(n(2, 9)),
        _ => certificates(n(2, 1), n(3, 15)),
    }
}
