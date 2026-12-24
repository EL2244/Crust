//! block DIR OUT PAYMENTS THREADS: proves the payments of code/systems/tower-specification on a chain of 25 epochs,
//! merges them into one proof and seals it. Each thread proves and merges a run of up to 912 payments.
use module::host::{Bundle, Host, Node, Stamp};
use module::registry::*;
use module::scenario;
use module::system::{check, load, write_seal, Timed};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
use tower::synthetic::{payments, Shape};
use trees::net::Net;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (n, threads): (usize, usize) = (a[3].parse().unwrap(), a[4].parse().unwrap());
    let (ledger, net) = (scenario::ledger(2), Net::test());
    let shape = Shape { seed: 1, payments: n, epochs: 25, offset: 4000, filler: 3000, oldest: false, wide: false, repeat: false };
    let (chain, paid) = payments(&ledger, &shape, |_, _| ());
    let (tip, runs) = (chain.len(), paid.chunks(n.div_ceil(threads).min(MV_STEPS)).collect::<Vec<_>>());
    let reads: usize = paid.iter().map(|p| p.version.witnesses[0].0.history.reads.len()).sum();
    println!("{n} payments with {reads} reads, in {} runs", runs.len());

    let next = AtomicUsize::new(0);
    let work = || {
        let system = load(&net, &a[1], "eight");
        let mut h = Host::new(&ledger, &net, &chain, Timed { system: &system, times: vec![] });
        let (mut done, mut seconds) = (vec![], [0.0; 2]);
        while let Some((i, run)) = Some(next.fetch_add(1, Ordering::Relaxed)).and_then(|i| Some((i, runs.get(i)?))) {
            let start = Instant::now();
            let pay = |p: &tower::synthetic::Signed| {
                let value = h.prove_value(&p.version);
                h.release(&p.version, value, &p.signatures).unwrap()
            };
            let stamps: Vec<_> = run.iter().map(pay).collect();
            let paid_at = start.elapsed().as_secs_f64();
            let s = h.gather(tip, &stamps).unwrap();
            seconds = [seconds[0] + paid_at, seconds[1] + start.elapsed().as_secs_f64() - paid_at];
            done.push((i, s.bundles, s.node.y, (*s.node.object).clone()));
        }
        (done, seconds, h.steps.len())
    };
    let results: Vec<_> = std::thread::scope(|s| {
        (0..threads).map(|_| s.spawn(work)).collect::<Vec<_>>().into_iter().map(|j| j.join().unwrap()).collect()
    });
    let (paying, merging) = (results.iter().map(|r| r.1[0]).sum::<f64>(), results.iter().map(|r| r.1[1]).sum::<f64>());
    let steps: usize = results.iter().map(|r| r.2).sum();
    let mut parts: Vec<_> = results.into_iter().flat_map(|r| r.0).collect();
    parts.sort_by_key(|p| p.0);

    let system = load(&net, &a[1], "eight");
    let mut h = Host::new(&ledger, &net, &chain, Timed { system: &system, times: vec![] });
    let stamp = |(_, bundles, y, object)| Stamp { bundles, node: Node { id: MV, y, anchor: Some(tip), object: Rc::new(object) } };
    let start = Instant::now();
    let all = parts.into_iter().map(stamp).reduce(|x, y| h.merge(tip, &x, Some(&y), |_| true).unwrap()).unwrap();
    let merging = merging + start.elapsed().as_secs_f64();
    println!("steps: {} to pay, {} to merge", 3 * n, steps - 3 * n + h.steps.len());
    println!("core-seconds for each payment: {:.3} to pay, {:.3} to merge", paying / n as f64, merging / n as f64);

    let (anchor, mut times) = (chain.anchor(tip).unwrap().word, vec![]);
    for _ in 0..9 {
        let start = Instant::now();
        let fresh = h.merge(tip, &all, None, |_| true).unwrap();
        let seal = h.seal(&fresh).unwrap();
        let (closed, e, start) = (start.elapsed().as_secs_f64(), seal.node.object.bytes(), Instant::now());
        let bundles: Vec<Bundle> = paid.iter().map(|p| Bundle::of(&ledger, &p.version.body)).collect();
        let hashed = start.elapsed().as_secs_f64();
        assert!(check(&system, &net, &bundles, &anchor, true, &e));
        times.push([closed, hashed, start.elapsed().as_secs_f64() - hashed]);
        write_seal(&system, &format!("{}/{n}", a[2]), &anchor, &bundles, &fresh.node.object, &seal.node.object);
    }
    let median = |i: usize| {
        let mut l: Vec<f64> = times.iter().map(|t| t[i]).collect();
        l.sort_by(f64::total_cmp);
        l[l.len() / 2]
    };
    println!("seconds to rerandomize and seal: {:.3}", median(0));
    println!("seconds to hash the bodies into words: {:.4}; to check the seal on the words: {:.4}", median(1), median(2));
}
