//! timings DIR store | steps | history | circuits | wide N.. | validate | cold | payment AGE | join: the times of notes/systems/build-timings.md, in seconds, on one core.
//! `store` keeps the compiled matrices in DIR, from which `steps`, `history`, `validate`, `cold` and `payment` start.
//! `join` times Serve, Join, Derive and Own, on the circuits that have them.
//! A time is the sum over the prover's steps, each with its own final check. Signing and the assembly of witnesses are left out.
use circuits::host::{setting, System, Timed};
use ledger::chain::{Block, Chain, Pack};
use ledger::fixture::Fixture;
use ledger::join::{self, Lane, Part, Promise, Slot, Store};
use ledger::scenario::{self, Run, ToyLane, Wallet};
use ledger::stamp::{root, Host, Stamp};
use ledger::{cmp, wire, Rng};
use prover::hash::plain;
use prover::node::{Object, Strings};
use std::time::Instant;

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}
/// The peak of resident memory, in MB.
fn peak() -> u64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    s.lines().find(|l| l.starts_with("VmHWM")).unwrap().split_whitespace().nth(1).unwrap().parse::<u64>().unwrap() / 1024
}
/// Runs f, and gives the time of the steps that it made.
fn timed<T>(h: &mut Host<Timed>, f: impl FnOnce(&mut Host<Timed>) -> T) -> (T, f64) {
    h.prover.times.clear();
    let r = f(h);
    (r, h.prover.times.iter().map(|x| x.1).sum())
}
/// Words in an epoch's tree.
const WORDS: usize = 3000;

fn main() {
    let start = Instant::now();
    let a: Vec<String> = std::env::args().collect();
    if !matches!(&a[2][..], "store" | "cold" | "payment") {
        prover::keep_memory();
    }
    let (net, frames) = setting(&a[1]);
    let mut system = match &a[2][..] {
        "cold" | "payment" | "history" | "validate" => System::stored(&net, &a[1], frames, &[5, 11]),
        "steps" => System::stored(&net, &a[1], frames, &[5, 11, 6, 7, 65]),
        _ => System::load(&net, &a[1], frames),
    };
    let loaded = start.elapsed().as_secs_f64();
    if a[2] == "payment" {
        (system.strings, system.relations.salt) = (Some(Strings::default()), Some([0; 4]));
    }
    let h = &mut Host::new(&net, Timed { system: &system, times: vec![] });
    let numbers = || a[3..].iter().map(|x| x.parse::<usize>().unwrap());
    match &a[2][..] {
        "store" => {
            system.proofs.save(&a[1]).unwrap();
            println!("start from the circuit files {loaded:.2}, memory {} MB", peak());
        }
        "steps" => {
            let mut f = Fixture::new(&net, 8, 0, 0);
            let (mut rows, mut stamps): ([Vec<f64>; 9], Vec<Stamp<Object>>) = Default::default();
            for p in f.payments(&net) {
                let (v, before) = timed(h, |h| f.before(h, &p));
                let (s, after) = timed(h, |h| f.after(h, &p, &v));
                stamps.push(s);
                rows[0].push(before);
                rows[1].push(after);
            }
            for w in stamps.windows(2) {
                let (m, merge) = timed(h, |h| h.merge(&f, &f.anchor, &w[0], &w[1]).unwrap());
                let cut = timed(h, |h| h.cut(&f, &f.anchor, &m, |b| *b == m.bodies[0]).unwrap()).1;
                let lift = timed(h, |h| h.cut(&f, &f.later, &m, |_| true).unwrap()).1;
                let (fresh, again) = timed(h, |h| h.cut(&f, &f.anchor, &m, |_| true).unwrap());
                let (block, seal) = timed(h, |h| h.seal(&fresh));
                let check = |s: &Stamp<Object>, block| {
                    let (e, t) = (s.node.object.bytes(), Instant::now());
                    assert!(system.check(&net, &s.bodies, &s.node.anchor, block, &e));
                    t.elapsed().as_secs_f64()
                };
                for (i, t) in
                    [merge, cut, lift, again + seal, seal, check(&m, false), check(&block, true)].into_iter().enumerate()
                {
                    rows[2 + i].push(t);
                }
            }
            let names = [
                "before approval",
                "after approval",
                "merge",
                "unmerge",
                "lift",
                "rerandomize and seal",
                "seal",
                "verify mergeable",
                "verify block",
            ];
            for (n, r) in names.iter().zip(rows) {
                println!("{n}: {:.4}", median(r[1..].to_vec()));
            }
            println!("bytes: {}, memory {} MB", stamps[0].node.object.bytes().len(), peak());
        }
        "history" => {
            for age in [0, 103, 1027, 4108, 8190] {
                let mut f = Fixture::new(&net, 4, age, WORDS / 10);
                let t = f
                    .payments(&net)
                    .iter()
                    .map(|p| (timed(h, |h| f.before(h, p)).1, system.relations.inner_time.get()))
                    .collect::<Vec<_>>();
                let (step, inner) = (median(t[1..].iter().map(|x| x.0).collect()), median(t[1..].iter().map(|x| x.1).collect()));
                println!("{} lookups: before approval {step:.3}, of which the history proof {inner:.3}", 2 * age);
            }
        }
        "circuits" => {
            (0..3).for_each(|_| drop(scenario::run(h, &mut ToyLane(Rng::seeded(2)), 70, 1)));
            for s in &system.proofs.frames.specs {
                let t: Vec<f64> = h.prover.times.iter().filter(|x| x.0 as u64 == s.id).map(|x| x.1).collect();
                println!("{}: {:.3}", s.name, median(t));
            }
        }
        "validate" => {
            let (mut lane, mut rng, mut w) = (ToyLane(Rng::seeded(2)), Rng::seeded(1), Wallet::single(&net, 1));
            let mut r = Run { chain: Chain::genesis(&net), blocks: vec![], objects: vec![], lane: &mut lane };
            r.fund(&net, &mut rng, &mut w, 1000);
            let mut bodies: Vec<_> = (0..500).map(|_| w.plan(&net, &mut rng, 2, &[[1; 4]], 5, 0).body(&net, 0, 3)).collect();
            bodies.sort_by(|x, y| cmp(&x.head.txid(&net), &y.head.txid(&net)));
            let x = wire::block(&Block { packs: vec![Pack { bodies, anchor: 1000, evidence: vec![0; 32] }], mints: vec![] });
            let t = Instant::now();
            let b = wire::parse_block(&x).unwrap();
            let words: Vec<_> = b.packs[0].bodies.iter().map(|y| y.words(&net)).collect();
            assert!(
                r.chain.check(&net, &b).is_ok()
                    && root(&net, &words, &r.chain.tip().word).is_some()
                    && wire::block_root(&net, &b) != [0; 4]
            );
            r.chain.push(&net, &b);
            println!("validating a block of 500 payments, without its proof: {:.3} ms each", 2.0 * t.elapsed().as_secs_f64());
        }
        "join" => {
            let f = Fixture::new(&net, 4, 1027, WORDS / 10);
            let (a, keys) = (f.anchor, f.wallet.notes.iter().map(|n| n.ka(&net, &f.wallet.addr)).collect::<Vec<_>>());
            let mut time = |name: String, kids: &[&Object], wit: &ledger::witness::Witness| {
                system.relations.inner_time.set(0.0);
                let runs: Vec<_> = (0..4).map(|_| (timed(h, |h| h.step(kids, wit, wit.out, a.word).object), system.relations.inner_time.get())).collect();
                let (step, inner) = (median(runs[1..].iter().map(|x| x.0 .1).collect()), median(runs[1..].iter().map(|x| x.1).collect()));
                println!("{name}: {step:.3}, of which the inner proof {inner:.3}");
                runs[0].0 .0.clone()
            };
            let own = |k: u64| ledger::cache::hs(&net, a.word, &[], &a, &keys.iter().map(|x| (*x, a.e - k)).collect::<Vec<_>>(), &f.epochs).unwrap();
            let part = |key, lo| Part { l: lo, lo, before: [0; 4], values: (lo..a.e).map(|e| net.fin(key, e)).collect() };
            let serve = |k: u64| join::serve(&net, a.word, &[], &a, &keys[..4].iter().map(|x| part(x, a.e - k)).collect::<Vec<_>>(), &f.epochs).unwrap();
            for k in [1027, 103] {
                time(format!("Own, {} rows", 8 * k), &[], &own(k).0);
            }
            for k in [1, 513, 1023] {
                time(format!("Serve, {} rows", 4 * k), &[], &serve(k).0);
            }
            let (wit, served) = serve(103);
            let proof = time("Serve, 412 rows".into(), &[], &wit);
            let lane = |key: &[u64; 4]| Lane { start: Promise::fresh(a.e - 103, a.e - 103, *key, [0; 4]), steps: 103, fold: false, write: true };
            let (wit, promised, p): (_, Store, _) = join::derive(&net, &served, &keys.iter().map(lane).collect::<Vec<_>>());
            let derived = time("Derive, 824 values".into(), &[&proof], &wit);
            let bind = |i: usize| if i < 4 { Slot::Bind(p[i].premise(&net), join::absent(&net, p[i].lo, p[i].t, p[i].key)) } else { Slot::Keep };
            time("Join".into(), &[&proof, &derived], &join::join(&net, &served, &promised, &std::array::from_fn(bind)).unwrap().0);
            println!("bytes of a cache: {}, memory {} MB", derived.bytes().len(), peak());
        }
        "wide" => {
            let mut f = Fixture::new(&net, numbers().max().unwrap(), 0, 0);
            let payments = f.payments(&net);
            let pay = |p| {
                let v = f.before(h, p);
                f.after(h, p, &v)
            };
            let stamps: Vec<_> = payments.iter().map(pay).collect();
            for n in numbers() {
                let run = |_| {
                    timed(h, |h| {
                        let all = h.merge_wide(&f, &f.later, &stamps[..n].iter().collect::<Vec<_>>()).unwrap();
                        h.seal(&all)
                    })
                    .1
                };
                let best = (0..3).map(run).fold(f64::MAX, f64::min);
                println!(
                    "{n} payments: {best:.2} s, {:.1} ms each, {} steps, memory {} MB",
                    1e3 * best / n as f64,
                    h.prover.times.len(),
                    peak()
                );
            }
        }
        _ => {
            let mut f = Fixture::new(&net, 1, numbers().next().unwrap_or(0) as u64, WORDS);
            let p = f.payments(&net).remove(0);
            let (v, before) = timed(h, |h| f.before(h, &p));
            let (s, after) = timed(h, |h| f.after(h, &p, &v));
            println!(
                "start {loaded:.2}, before approval {before:.2}, after approval {after:.2}, sum {:.2}, memory {} MB",
                loaded + before + after,
                peak()
            );
            if a[2] == "payment" {
                println!("digests {:016x} {:016x}", plain(&v[0].object.bytes())[0], plain(&s.node.object.bytes())[0]);
            }
        }
    }
}
