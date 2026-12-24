//! The timed runs that both designs share.
use crate::{plan::*, pool::*, sample::*, trees::*, *};
use std::time::Instant;
use step::{Coins, Registry};

pub fn median(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
pub fn timed<T>(f: impl FnOnce() -> T) -> (T, f64) { let t = Instant::now(); let x = f(); (x, t.elapsed().as_secs_f64()) }
pub fn peak_mb() -> u64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    s.lines().find(|l| l.starts_with("VmHWM")).unwrap().split_whitespace().nth(1).unwrap().parse::<u64>().unwrap() / 1000
}
fn receive(pool: &mut Pool, pay: &[Payment]) { for p in pay { for o in p.values.iter().chain([&p.authority]) { assert!(pool.receive(o.clone())); } } }
fn roots(pay: &[Payment]) -> (Vec<Dg>, Vec<Dg>) { (pay.iter().flat_map(|p| p.values.iter().map(|o| o.root)).collect(), pay.iter().map(|p| p.authority.root).collect()) }
fn release<'a>(r: &'a Registry, l: &'a Layout, pay: &[Payment], log: &mut Vec<(Kind, f64)>) -> Vec<u8> {
    let mut pool = Pool::new(r, l); receive(&mut pool, pay);
    let o = pool.make(&target(pay), Goal::Release(1), &Coins::default()).unwrap();
    log.extend(pool.log); o.encode()
}
fn take(pool: &mut Pool, bytes: &[u8], pay: &[Payment]) { let t = target(pay); assert!(pool.receive_release(bytes, &Listing::whole(&t), t.lanes[0].leaves(), &t.authority)); }

/// A block whose payments are checked and merged at the first level as they arrive: ms per payment before and after the list closes, and the seal.
pub fn arrival(r: &Registry, l: &Layout, pay: &[Payment], log: &mut Vec<(Kind, f64)>) -> (f64, f64, Vec<u8>) {
    let mut pool = Pool::new(r, l);
    let c = pay[0].values.len();
    let before = timed(|| for batch in pay.chunks(if c == 1 { 32 } else { 64 }) {
        receive(&mut pool, batch);
        if batch.len() < 16 { continue; }
        let (v, a) = roots(batch);
        for (x, y) in v.chunks(32).zip(a.chunks(32)) { assert!(pool.arrive(x, y)); }
        for x in v[v.len().min(32 * a.len().div_ceil(32))..].chunks(64) { assert!(pool.arrive(x, &[])); }
    }).1;
    let (seal, after) = timed(|| pool.make(&target(pay), Goal::Seal, &Coins::default()).unwrap());
    log.extend(pool.log);
    (1e3 * before / pay.len() as f64, 1e3 * after / pay.len() as f64, seal.encode())
}
/// Seconds from checked proofs in sorted order to the seal.
pub fn sorted(r: &Registry, l: &Layout, pay: &[Payment], log: &mut Vec<(Kind, f64)>) -> f64 {
    let mut pool = Pool::new(r, l); receive(&mut pool, pay);
    let (seal, t) = timed(|| pool.make(&target(pay), Goal::Seal, &Coins::default()).unwrap());
    assert!(check_seal(r, l, &seal.encode(), &target(pay)));
    log.extend(pool.log); t
}

/// one: payments of one cell, two: of two cells (or none). sizes: the blocks to seal from sorted proofs.
pub fn run(r: &Registry, l: &Layout, one: &[Payment], two: &[Payment], sizes: &[usize], runs: usize) {
    let (mut log, coins) = (vec![], Coins::default());
    arrival(r, l, &one[..64.min(one.len())], &mut vec![]); // a first pass fills the caches
    let check = |p: &Payment| timed(|| assert!(r.check(&p.values[0]) && r.check(&p.authority))).1 * 1e3;
    println!("a relay's check of one payment: {:.2} ms", median(one.iter().take(64).map(check).collect()));
    for n in sizes.iter().filter(|n| **n <= one.len()) {
        let t = median((0..if *n > 512 { 1 } else { runs }).map(|_| sorted(r, l, &one[..*n], &mut log)).collect());
        println!("sorted, {n} payments: {t:.2} s, {:.1} ms per payment", 1e3 * t / *n as f64);
    }
    for (name, pay) in [("one cell", one), ("two cells", two)] { for n in [1, 16, 128, 512, 1536] {
        if n > pay.len() || name == "two cells" && n != 512 { continue; }
        let v: Vec<_> = (0..if n > 512 { 1 } else { runs }).map(|_| arrival(r, l, &pay[..n], &mut log)).collect();
        let (a, b) = (median(v.iter().map(|x| x.0).collect()), median(v.iter().map(|x| x.1).collect()));
        let t = target(&pay[..n]);
        let c = median((0..9).map(|_| timed(|| assert!(check_seal(r, l, &v[0].2, &t))).1 * 1e3).collect());
        println!("in order of arrival, {n} payments of {name}: checks and first level {a:.1} ms, then {b:.1} ms, in all {:.1} ms per payment; seal {} B, checked in {c:.1} ms", a + b, v[0].2.len());
    } }
    println!("peak memory so far: {} MB", peak_mb());
    // a new list from kept wide objects
    for n in [16, 64] {
        let mut pool = Pool::new(r, l); receive(&mut pool, &one[..n]);
        for b in one[..n].chunks(16) { let (v, a) = roots(b); assert!(pool.arrive(&v, &a)); }
        let t = median((0..runs).map(|i| { let mut p = one[..n].to_vec(); p.remove(i);
            let t = timed(|| pool.make(&target(&p), Goal::Seal, &coins).unwrap()).1; pool.forget(|o| o.rank > l.inner.0); t }).collect());
        log.extend(pool.log);
        println!("a new seal from kept wide objects, {n} payments less one: {t:.2} s");
    }
    for n in [64, 512, 1024] { if n <= one.len() {
        let (a, b) = one[..n].split_at(n / 2);
        let (x, y) = (release(r, l, a, &mut log), release(r, l, b, &mut log));
        let c = median((0..9).map(|_| timed(|| take(&mut Pool::new(r, l), &x, a)).1 * 1e3).collect());
        let merge = |want: &[Payment], both: bool, log: &mut Vec<_>| median((0..runs).map(|_| {
            let mut pool = Pool::new(r, l); take(&mut pool, &x, a); if both { take(&mut pool, &y, b); }
            let t = timed(|| pool.make(&target(want), Goal::Release(2), &coins).unwrap()).1; log.extend(pool.log); t }).collect());
        let (m, d) = (merge(&one[..n], true, &mut log), merge(&a[1..], false, &mut log));
        println!("two releases of {} cells merged: {m:.2} s; one payment dropped from one: {d:.2} s; a release of {} B is checked in {c:.1} ms", n / 2, x.len());
    } }
    for k in KINDS {
        let mut v: Vec<f64> = log.iter().filter(|x| x.0 == k).map(|x| x.1).collect();
        if v.is_empty() { continue; }
        v.sort_by(f64::total_cmp);
        println!("step {}: median {:.2} s, least {:.2} s, {} runs", k.name(), v[v.len() / 2], v[0], v.len());
    }
}
