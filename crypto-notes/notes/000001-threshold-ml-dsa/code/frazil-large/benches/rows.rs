//! Benchmark rows: bytes, rounds and processor time, each signature checked by the stock verifiers. A run makes a key,
//! one batch of kits and as many batches of attempts as these serve, and signs until the attempts or the kits are spent.
//! First signatures have a setting of their own. The row store-pool is the most that a holder has in memory after a
//! batch, counted as if packed: attempts, kits and, with absent holders, the load.
//! cargo bench -p frazil-large --bench rows [-- quick | T-of-N ...] [attempts=K] [kits=K] [batches=B]
//! [circuits=short] [keys=three] [run=R] [firsts=F] [chain=W], for chains of three with W bodies a round,
//! [absent=K], for the form with absent holders, K of which miss all batches
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, World};
use frazil_large::profile::Profile;
use harness::meter::Phase::Offline;
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};
use mldsa::Set::MlDsa65;

const DESIGN: &str = "frazil-large";

fn argument(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(name)?.strip_prefix('=').map(String::from))
}

fn number(name: &str, or: usize) -> usize {
    argument(name).map_or(or, |v| v.parse().expect("a number"))
}

fn cell(p: Profile) {
    let p = if argument("keys").is_some() { p.on_groups() } else { p };
    let (p, away) = (if argument("absent").is_some() { p.with_absent() } else { p }, number("absent", 0));
    let (n, members) = (p.terms.n, (0..p.terms.n - away).collect::<Vec<_>>());
    let here = p.among(&members, common::slots(&p, n - away)).expect("enough holders");
    let usual = if bench::quick() { [here.values(); 2] } else { common::sizes(&here) };
    let sizes = [number("attempts", usual[0]), number("kits", usual[1])];
    let (short, width) = (argument("circuits").is_some(), number("chain", 0));
    let batches = number("batches", (sizes[1] / sizes[0] / (1 + p.chain as usize)).max(1));
    let under = |sizes: [usize; 2], batches: usize, short: bool| {
        let setting = Setting::new(p.t, n, p.terms.f)
            .with("batch", sizes[0])
            .with("kits", sizes[1])
            .with("batches", batches)
            .with("slots", here.terms.slots)
            .with("chain", width)
            .with("keys", 2 + p.groups as usize)
            .with_text("circuits", if short { "short" } else { "deep" })
            .with_text("keygen", "run");
        if p.absent { setting.with("absent", away) } else { setting }
    };
    let (setting, small) = (under(sizes, batches, short), [3, 4].map(|x| x * (1 + p.chain as usize)));
    let (mut made, mut m, mut last) = (Meter::new(n), Meter::new(n), (0u64, Vec::new()));
    let mut w = World::made(&mut made, &p, Seeds::Run(number("run", 0) as u64));
    let (mut firsts, mut load) = (Vec::new(), Meter::new(n));
    if p.chain {
        w.coordinator.reschedule(3, width).unwrap();
    }
    if p.absent {
        w.seat(&members);
    }
    (w.sizes, w.short) = (small, true);
    for _ in 0..number("firsts", if bench::quick() { 1 } else { 4 }) {
        firsts.push(Meter::new(n));
        w.sign(firsts.last_mut().unwrap(), &w.signers(0), b"", b"first").unwrap();
        w.discard();
    }
    let before = w.coordinator.counts;
    let from = w.made;
    (w.sizes, w.short, w.last, w.no_kits, w.pooled) = (sizes, short, from + batches as u64, true, 0);
    let most = |x: &[u64]| *x.iter().max().unwrap() as f64;
    let show = |what: &str, unit: &'static str, x: f64, by: usize| {
        Row::mean(DESIGN, &setting, what, unit, &[(x, by as u64)]).print()
    };
    if p.absent {
        w.load(&mut load).unwrap();
        let x = load.of(Offline);
        show("bytes-load", "B", most(&x.sent), 1);
        show("in-bytes-load", "B", most(&x.received), 1);
        show("coordinator-bytes-load", "B", x.received.iter().sum::<u64>() as f64, 1);
        show("rounds-load", "count", x.rounds as f64, 1);
        let time = |what: &str, seconds: f64| Row::median(DESIGN, &setting, what, &[(seconds, 1)]).print();
        time("cpu-party-load", x.cpu.iter().copied().fold(0.0, f64::max));
        time("cpu-coordinator-load", x.coordinator_cpu);
        time("wall-load", x.wall);
    }
    w.batch(&mut m, true).unwrap();
    let kits = m.of(Offline).clone();
    let signed = (0u64..).find(|i| match w.sign(&mut m, &w.signers(0), b"", &i.to_le_bytes()) {
        Ok(sig) => {
            last = (*i, sig);
            false
        }
        Err(why) => why == Fail::Stop || panic!("{why:?}"),
    });
    let (all, c, signed) = (m.of(Offline), w.coordinator.counts, signed.unwrap() as usize);
    let batches = (w.made - from) as usize;
    let less = |a: &[u64], b: &[u64]| most(&a.iter().zip(b).map(|(x, y)| x - y).collect::<Vec<_>>());
    show("bytes-attempt", "B", less(&all.sent, &kits.sent), batches * sizes[0]);
    show("in-bytes-attempt", "B", less(&all.received, &kits.received), batches * sizes[0]);
    show("bytes-kit", "B", most(&kits.sent), sizes[1]);
    show("in-bytes-kit", "B", most(&kits.received), sizes[1]);
    show("rounds-kits", "count", kits.rounds as f64, 1);
    show("rounds-attempts", "count", (all.rounds - kits.rounds) as f64, batches);
    let (tested, passed) = (c.tested - before.tested, c.passed - before.passed);
    show("attempts", "count", tested as f64, signed);
    show("kits-used", "count", (c.spent[1] - before.spent[1]) as f64, signed);
    show("bodies", "count", (c.bodies - before.bodies) as f64, signed);
    show("test-rate", "count", passed as f64, tested as usize);
    show("format-rate", "count", signed as f64, passed as usize);
    m.store(w.stored);
    Row::exact(DESIGN, &setting, "store-pool", w.pooled, "B").print();
    // Batches are of two kinds, so no one row gives their rounds.
    let keep = |r: &&Row| !r.what.ends_with("-first") && r.what != "rounds-offline";
    bench::rows(DESIGN, &setting, &[m]).iter().filter(keep).for_each(Row::print);
    bench::rows(DESIGN, &setting, &[made]).iter().for_each(Row::print);
    if !firsts.is_empty() {
        bench::rows(DESIGN, &under(small, 1, true), &firsts)
            .iter()
            .filter(|r| r.what.ends_with("-first"))
            .for_each(Row::print);
    }
    let verify = || assert!(mldsa::verify::verify(MlDsa65, &w.pk(), b"", &last.0.to_le_bytes(), &last.1));
    Row::exact(DESIGN, &setting, "verify-bytes", last.1.len(), "B").print();
    Row::time(DESIGN, &setting, "verify-time", verify).print();
}

fn main() {
    let cells = [(5, 7, 2), (9, 13, 4), (17, 25, 8), (34, 50, 16), (67, 100, 33)];
    let named = std::env::args().skip(1).any(|a| a.contains("-of-"));
    let all: Vec<_> = cells[..if named { 5 } else { 3 }].iter().map(|c| (c.0, c.1)).collect();
    for (t, n) in bench::cells(&all) {
        let c = cells.iter().find(|c| (c.0, c.1) == (t, n)).unwrap();
        cell(Profile { chain: number("chain", 0) > 0, ..Profile::row(t, n, c.2).expect("a row") });
    }
}
