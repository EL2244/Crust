//! times DEBTS ALONE [RUNS]: times the same operations on both registries in turn, on one thread, and compares the medians and
//! the fastest runs.
//! The payments have one group and a hidden signer. The devices' time is left out.
use debts::{device::*, host::*, provers::*, registry::*, world::*};
use ledger::{net::Net, Rng};
use prover::node::Provers;
use std::collections::BTreeMap;
use std::time::Instant;

fn timed<T>(f: impl FnOnce() -> T) -> (f64, T) {
    let t = Instant::now();
    let x = f();
    (t.elapsed().as_secs_f64(), x)
}
fn main() {
    let (arg, net): (Vec<String>, _) = (std::env::args().skip(1).collect(), Net::test());
    if arg.len() < 2 {
        eprintln!("usage: times DEBTS ALONE [RUNS]");
        std::process::exit(2);
    }
    let (net, ring, runs) = (&net, &Ring::new(&net), arg.get(2).map_or(3, |x| x.parse().unwrap()));
    let loaded = [Loaded::new(net, &arg[0], Some(ring)), Loaded::new(net, &arg[1], None)];
    let mut hosts = [0, 1].map(|i| Host::new(net, ring, i == 0, Real::new(&loaded[i], ring), 1));
    let (mut rng, mut w, mut sole) =
        (Rng::seeded(1), Wallet::new(net, ring, 1, 1, &[false]), Wallet::new(net, ring, 2, 1, &[true]));
    let c = chain(net, &mut rng, &mut [&mut w, &mut sole], 16);
    let (a, tip, to) = (c.anchors[3], c.tip(), w.addr.pk);
    let plans: Vec<_> = (0..16).map(|_| w.plan(net, &mut rng, 1, to)).collect();
    let (mut best, mut forms) = (BTreeMap::<&str, [Vec<f64>; 2]>::new(), [vec![], vec![]]);
    let mut note = |what, i: usize, t: f64| best.entry(what).or_default()[i].push(t);
    for plan in &plans {
        let (body, s) = (plan.body(net, a.e, 3), w.approve(net, ring, 0, plan));
        for (i, h) in hosts.iter_mut().enumerate() {
            let (t, v) = timed(|| h.value(&c, &a, plan, &body));
            let (u, f) = timed(|| h.release(&c, &a, &w.account, plan, &body, &v, &[s.clone()]));
            note("1 the wallet's proving", i, t + u);
            note("2 of which after approval", i, u);
            // Check starts from the bytes
            let (p, row) = (&h.base.prover, f.row.as_ref().map(|r| &r.bytes[..]));
            let bytes = f.node.object.bytes();
            let (t, ok) = timed(|| check(net, ring, p, &f.bodies, &a.word, row, false, &bytes));
            assert!(ok);
            note("3 Check", i, t);
            let sys = &loaded[i].system;
            let master = timed(|| sys.frames.check_master(&sys.key, &f.node.object, &mut *sys.oracle())).0;
            note("4 of which the proof and the main matrices", i, master);
            forms[i].push(f);
        }
    }
    for _ in 0..runs {
        for (i, h) in hosts.iter_mut().enumerate() {
            let f: Vec<_> = forms[i].iter().collect();
            note("5 merging two payments", i, timed(|| h.merge(&c, &tip, &f[..2], false)).0);
            note("6 one payment to a block", i, timed(|| h.to_block(&c, &tip, f[0])).0);
            for (what, n, large) in [
                ("7 eight payments to a block", 8, false),
                ("8 sixteen payments to a block", 16, false),
                ("8 the same on the leaf of 32 rows", 16, true),
            ] {
                let (t, b) = timed(|| {
                    let m = h.merge(&c, &tip, &f[..n], large);
                    h.seal(&m)
                });
                assert!(h.check(&b, true));
                note(what, i, t);
            }
        }
        let (h, plan, m) = (&mut hosts[0], sole.plan(net, &mut rng, 1, to), sole.devices[0].export(&ring.p).unwrap());
        let (body, id) = (plan.body(net, a.e, 3), plan.head.txid(net));
        let t = timed(|| {
            let (d, v) = (m.draw(net, &ring.p, &mut rng, &message(net, &plan), &id), h.value(&c, &a, &plan, &body));
            let p = h.start(&v, &sole.account, &plan);
            let p = h.link(&p, Some(v.y), 0, &m, &d, id);
            h.close(&c, &a, &p, &plan, &body, None, None)
        });
        note("9 the wallet's proving for a clear signer", 0, t.0);
    }
    let hidden = best["1 the wallet's proving"][1].clone();
    best.get_mut("9 the wallet's proving for a clear signer").unwrap()[1] = hidden;
    println!("operation: median seconds with debts, with the hidden signer alone, ratio; the same for the fastest runs");
    best.iter().for_each(|(what, t)| println!("{}: {}", &what[2..], line(t)));
    println!("circuit, id: the same for one proof (a leaf's time leaves out its witness)");
    for s in specs(Some(ring)) {
        let t = [0, 1].map(|i| hosts[i].base.prover.times.iter().filter(|t| t.0 as u64 == s.id).map(|t| t.1).collect::<Vec<_>>());
        if !t[0].is_empty() {
            println!("{:>4} {:>2}: {}", s.name, s.id, line(&t));
        }
    }
}
fn line(t: &[Vec<f64>; 2]) -> String {
    let mut t = t.clone();
    t.iter_mut().for_each(|v| v.sort_by(f64::total_cmp));
    let at = |f: fn(&Vec<f64>) -> f64| {
        if t[1].is_empty() {
            format!("{:.4}", f(&t[0]))
        } else {
            format!("{:.4} {:.4} {:.2}", f(&t[0]), f(&t[1]), f(&t[0]) / f(&t[1]))
        }
    };
    format!("{}; {}", at(|v| v[v.len() / 2]), at(|v| v[0]))
}
