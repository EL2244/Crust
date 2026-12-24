//! Bytes, rounds and processor time of each kind of dispute: cargo run --example trials --features lab -- F OUT [KINDS]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Lie, World, last, once};
use frazil_robust::ahead::Stage;
use frazil_robust::letter::{NEXT, STEP, SUMS};
use harness::meter::Phase::Online;
use harness::{Meter, seed::Seeds};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [f, out] = [1, 2].map(|i| args[i].parse::<usize>().unwrap());
    let run: Lie = Box::new(|j, p, b, x| {
        let first = |s: &Stage| matches!(s, Stage::Run(r, _) if r.done() == 0);
        if j == 1 && last(b).0 == STEP && p.ahead().is_some_and(|a| first(&a.stage)) {
            x.as_mut().unwrap()[9] ^= 1;
        }
    });
    let all = [
        ("dispute", once(1, NEXT, 2, 40)),
        ("audit", once(1, SUMS, 1, -1)),
        ("run", run),
        ("batch", once(1, STEP, 20, 9)),
    ];
    for (what, lie) in all.into_iter().filter(|x| args.len() < 4 || args[3].contains(x.0)) {
        let mut w = World::dealt(f, Seeds::Run(1), false).small(if what == "dispute" { 6 } else { 36 });
        let n = w.p.n;
        let meter = || if n > 19 { Meter::new(n).with_long_steps() } else { Meter::new(n) };
        (w.lie, w.apart) = (Some(lie), Some(meter()));
        w.choose(|c| c.preparers >>= out);
        if what == "dispute" {
            w.last = 1;
            w.sign(&mut meter(), b"", b"m");
        } else {
            w.batch(&mut meter());
        }
        let t = w.apart.as_ref().unwrap().of(Online);
        assert!(t.rounds > 0, "the lie of the kind {what} started no dispute");
        let (most, cpu) = (
            |v: &[u64]| *v.iter().max().unwrap() as f64 / 1e3,
            t.cpu.iter().fold(0.0, |a: f64, b| a.max(*b)),
        );
        let gone = w.p.all() & !w.coordinator.active();
        println!(
            "{what} among {n} less {out}: {:.1} kB sent, {:.1} received, {} rounds, {cpu:.2} s, out {gone:b}",
            most(&t.sent),
            most(&t.received),
            t.rounds
        );
    }
}
