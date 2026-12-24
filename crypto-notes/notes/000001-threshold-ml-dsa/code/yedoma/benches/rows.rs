//! Benchmark rows: bytes, rounds and processor time, each signature checked by the stock verifiers. The first batch
//! fills the pool, or the first two with ahead=yes, and rows of their own sum this work. The other rows count the steady
//! state: signing on a full pool, and the batches that fill it again. These count as offline, since a spare batch of 32
//! would leave a chance of 0.1% that a signature waits. First signatures take an empty pool and batches of 8, raised to
//! whole slots.
//! cargo bench -p yedoma --bench rows [-- quick | T-of-N ...] [batch=K] [batches=B] [firsts=F] [runs=R]
//! [at-once=A] [ahead=yes] [streams=aes|keccak|whitened] [keygen=dealt] [guards=yes|lean, under the feature sealed].
//! T approve. With N = 2T - 1, and on T slots with N = 3T - 2, all holders are online. In the cells 7-of-10 and
//! 17-of-25 the same T = 2f + 1 prepare, are online and approve. The engine refuses guards on whitened streams.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, World};
use harness::meter::Phase::{Offline, Online};
use harness::meter::Tally;
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};
use seed_engine::keys::Long;
use yedoma::coordinator::Counts;
use yedoma::profile::Profile;

const DESIGN: &str = "yedoma";

fn argument(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(name)?.strip_prefix('=').map(String::from))
}

fn number(name: &str, or: usize) -> usize {
    argument(name).map_or(or, |v| v.parse().expect("a number"))
}

fn most(v: &[u64]) -> f64 {
    v.iter().copied().max().unwrap_or(0) as f64
}

/// The greatest sum over both phases of signing.
fn both(m: &Meter, of: fn(&Tally) -> &Vec<u64>) -> f64 {
    most(&of(m.of(Offline)).iter().zip(of(m.of(Online))).map(|(a, b)| a + b).collect::<Vec<_>>())
}

fn cell(t: usize, n: usize, batches: usize, at_once: usize) {
    let p = if n == 2 * t - 1 {
        Profile::least(t - 1)
    } else if n == 3 * t - 2 {
        Profile::packed(t - 1)
    } else {
        Profile { n, approvers: t, ..Profile::least(t / 2) }
    };
    let sealed = argument("guards");
    #[cfg(feature = "sealed")]
    let p = match sealed.as_deref() {
        Some("yes") => p.under(yedoma::sealed::Seals::All),
        Some("lean") => p.under(yedoma::sealed::Seals::Lean),
        Some(_) => panic!("guards takes yes or lean"),
        None => p,
    };
    assert!(cfg!(feature = "sealed") || sealed.is_none());
    let whole = |size: usize| size.next_multiple_of(p.slots).min(64 / p.slots * p.slots);
    let size = whole(number("batch", if bench::quick() { 8 } else { 32 }));
    let is = |name, value| argument(name).as_deref() == Some(value);
    let (keccak, dealt, ahead) = (is("streams", "keccak"), is("keygen", "dealt"), is("ahead", "yes"));
    let (long, form) = if keccak { (Long::Keccak, "keccak") } else { (Long::Aes, "aes") };
    #[cfg(feature = "whitened")]
    let (long, form) = if is("streams", "whitened") { (Long::Whitened, "whitened") } else { (long, form) };
    let named = |size, ahead| {
        let plain = Setting::new(t, n, p.f)
            .with("online", p.t)
            .with("batch", size)
            .with("slots", p.slots)
            .with("at-once", at_once)
            .with_text("ahead", if ahead { "yes" } else { "no" })
            .with_text("streams", form)
            .with_text("keygen", if dealt { "dealt" } else { "run" });
        if let Some(form) = &sealed { plain.with_text("guards", form) } else { plain }
    };
    let setting = named(size, ahead);
    let (batches, runs) = (number("batches", batches), number("runs", if bench::quick() { 1 } else { 2 }));
    let (mut steady, mut fills, mut firsts, mut used) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut pool, mut length) = (0, 0);
    // Among 25 holders each step is long, so no first party runs alone.
    let meter = || if n == 25 { Meter::new(n).with_long_steps() } else { Meter::new(n) };
    for run in 0..runs as u64 {
        let (mut m, seeds) = (meter(), Seeds::Run(run));
        let mut w = if dealt {
            World::dealt(&p, long, seeds)
        } else {
            World::generated(&mut m, &p, long, seeds).expect("a key")
        };
        w.coordinator.at_once = at_once;
        m.store(w.stored);
        for _ in 0..number("firsts", if bench::quick() { 1 } else { 48 / n }) {
            let mut first = meter();
            length = w.sign(&mut first, b"", b"first", 8).expect("a signature").len();
            firsts.push(first);
            w.discard();
        }
        let mut fill = meter();
        w.coordinator.ahead = ahead;
        for _ in 0..1 + ahead as usize {
            w.batch(&mut fill, size).expect("a batch");
        }
        fills.push(fill);
        pool = w.parties.iter().map(|p| p.held_bytes()).max().unwrap();
        // The count ends when the pool is full again, in the middle of a signature.
        let (before, mut signed) = (w.coordinator.counts, 0u64);
        w.last = w.batches + batches as u64;
        while w.batches < w.last || signed == 0 {
            w.last = w.last.max(w.batches + 1);
            match w.sign(&mut m, b"", &signed.to_le_bytes(), size) {
                Ok(sig) => (signed, length) = (signed + 1, sig.len()),
                Err(why) => assert_eq!(why, Fail::Empty),
            }
        }
        let of = |c: &Counts| [c.started + c.void, c.kept, c.gates, c.bands, c.void];
        let (now, then) = (of(&w.coordinator.counts), of(&before));
        used.push((core::array::from_fn::<_, 5, _>(|i| now[i] - then[i]), signed));
        steady.push(m);
    }
    let all = bench::rows(DESIGN, &setting, &steady);
    // A run drops its other attempts at the first pass, so only one attempt at a time gives the pass rate.
    let shown = |r: &&Row| !r.what.ends_with("-first") && (at_once == 1 || r.what != "accept");
    all.iter().filter(shown).for_each(Row::print);
    if !firsts.is_empty() {
        let rows = bench::rows(DESIGN, &named(whole(8), false), &firsts);
        rows.iter().filter(|r| r.what.ends_with("-first")).for_each(Row::print);
    }
    let mean =
        |what: &str, unit, each: Vec<(f64, u64)>| Row::mean(DESIGN, &setting, what, unit, &each).print();
    for (i, what) in
        ["attempts-used", "kept-used", "gates-used", "bands-used", "void-used"].iter().enumerate()
    {
        mean(what, "count", used.iter().map(|u| (u.0[i] as f64, u.1)).collect());
    }
    // These two vary far less than the rows for a signature (5.14 attempts in the mean if at-once is 1).
    let attempt = |of| steady.iter().zip(&used).map(|(m, u)| (both(m, of), u.0[0])).collect();
    mean("bytes-attempt", "B", attempt(|x| &x.sent));
    mean("in-bytes-attempt", "B", attempt(|x| &x.received));
    let fill = |of: &dyn Fn(&Tally) -> f64| fills.iter().map(|m| (of(m.of(Offline)), 1)).collect();
    mean("bytes-fill", "B", fill(&|x| most(&x.sent)));
    mean("in-bytes-fill", "B", fill(&|x| most(&x.received)));
    mean("rounds-fill", "count", fill(&|x| x.rounds as f64));
    let times: Vec<_> = fill(&|x| x.cpu.iter().copied().fold(0.0, f64::max));
    Row::median(DESIGN, &setting, "cpu-party-fill", &times).print();
    Row::exact(DESIGN, &setting, "verify-bytes", length, "B").print();
    Row::exact(DESIGN, &setting, "store-pool", pool, "B").print();
}

fn main() {
    // T, N and the batches of a run.
    let least = [(2, 3, 16), (3, 5, 16), (5, 9, 10), (9, 17, 4)];
    let cells = [&least[..], &[(2, 4, 16), (3, 7, 16), (4, 10, 10), (5, 13, 8), (7, 10, 10)]].concat();
    let mut all: Vec<_> = cells.iter().map(|c| (c.0, c.1)).collect();
    // These cells take hours of processor time, and run only when they are named.
    all.extend(
        [9, 17].map(|t| (t, 25)).iter().filter(|c| std::env::args().any(|a| a == format!("{}-of-25", c.0))),
    );
    for (t, n) in bench::cells(&all) {
        let batches =
            if bench::quick() { 2 } else { cells.iter().find(|c| (c.0, c.1) == (t, n)).map_or(1, |c| c.2) };
        match argument("at-once") {
            None if !bench::quick() && n < 25 => [1, 8].into_iter().for_each(|k| cell(t, n, batches, k)),
            _ => cell(t, n, batches, number("at-once", 1)),
        }
    }
}
