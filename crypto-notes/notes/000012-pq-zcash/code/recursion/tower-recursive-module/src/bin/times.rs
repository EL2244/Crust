//! times DIR [RUNS]: medians, in seconds on one core, of each kind of step and of the validator's check.
use module::host::Host;
use module::scenario::{self, Kind};
use module::system::{check, load, Timed};
use std::time::Instant;
use trees::net::Net;

fn median(mut l: Vec<f64>) -> f64 {
    l.sort_by(f64::total_cmp);
    l[l.len() / 2]
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (ledger, net, tip, runs) = (scenario::ledger(16), Net::test(), 8800, a.get(2).map_or(9, |x| x.parse().unwrap()));
    let start = Instant::now();
    let system = load(&net, &a[1], "eight");
    println!("loading the circuits and computing the key: {:.2}", start.elapsed().as_secs_f64());
    let kind = |i: u64| Kind {
        groups: 1,
        t: if i == 0 { 4 } else { 1 },
        members: if i == 0 { 5 } else { 1 },
        born: 5,
        anchor: tip - 1 - i,
    };
    let (chain, paid) = scenario::run(&ledger, tip, 3000, &(0..33).map(kind).collect::<Vec<_>>(), |_, _| ());
    let mut h = Host::new(&ledger, &net, &chain, Timed { system: &system, times: vec![] });
    let (mut history, mut after, mut stamps) = (vec![], vec![], vec![]);
    for (i, p) in paid.iter().enumerate() {
        for _ in 0..if i == 0 { runs } else { 1 } {
            let value = h.prove_value(&p.version);
            history.push(system.relations.inner_time.get());
            let start = Instant::now();
            stamps.push(h.release(&p.version, value, &p.signatures).unwrap());
            after.extend((i > 0).then(|| start.elapsed().as_secs_f64()));
        }
    }
    let start = Instant::now();
    let merged = h.gather(tip, &stamps[runs..]).unwrap();
    let each = start.elapsed().as_secs_f64() / merged.bundles.len() as f64;
    let mut checks = [vec![], vec![]];
    for _ in 0..runs {
        let fresh = h.merge(tip, &merged, None, |_| true).unwrap();
        for (block, s) in [h.seal(&fresh).unwrap(), fresh].iter().rev().enumerate() {
            let (e, start) = (s.node.object.bytes(), Instant::now());
            assert!(check(&system, &net, &s.bundles, &chain.anchor(tip).unwrap().word, block == 1, &e));
            checks[block].push(start.elapsed().as_secs_f64());
        }
    }
    for s in &system.proofs.frames.specs {
        println!("{}: {:.3}", s.name, median(h.prover.times.iter().filter(|t| t.0 as u64 == s.id).map(|t| t.1).collect()));
    }
    println!("the history proof within pay (4 reads): {:.3}", median(history));
    println!("a payment of one group, after approval: {:.3}", median(after));
    println!("merging 32 single bundles, for each: {each:.3}");
    let [pool, block] = checks.map(median);
    println!("check of a mergeable proof: {pool:.4}; of a block proof: {block:.4}");
}
