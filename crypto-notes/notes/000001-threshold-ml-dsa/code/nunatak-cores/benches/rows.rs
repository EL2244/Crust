//! Benchmark rows: bytes, rounds and processor time of both forms, each signature checked by the stock verifiers.
//! The first batch fills the pool and has rows of its own. The other rows count the steady state: signing on a full
//! pool, and the batches that fill it again. First signatures come from an empty pool, under the setting batch = 4.
//! cargo bench -p nunatak-cores --bench rows [-- quick | T-of-N ...] [form=exact|coarse] [stages=1|3|6] [batch=K]
//! [batches=B] [firsts=F] [runs=R] [streams=aes|keccak] [keygen=dealt] [ahead=no]
//! [turns=yes, or approve=A with A = 2T - 1] [guards=yes (the sealed form)]. With N = 3T - 2 all holders prepare, on T
//! slots. In turns, 2T - 1 approve and T of them sign.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, World};
use harness::meter::Phase::{Offline, Online};
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};
use nunatak_cores::coordinator::Counts;
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::Long;

/// The attempts of a batch toward a first signature.
const SMALL: usize = 4;

fn argument(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(name)?.strip_prefix('=').map(String::from))
}

fn number(name: &str, or: usize) -> usize {
    argument(name).map_or(or, |v| v.parse().expect("a number"))
}

fn most(v: &[u64]) -> f64 {
    v.iter().copied().max().unwrap_or(0) as f64
}

fn cell(form: Form, t: usize, n: usize, batches: usize) {
    let design = if form == Form::Exact { "nunatak-plain-cores" } else { "nunatak-cores" };
    let (stages, size) = (number("stages", 3), number("batch", if bench::quick() { 8 } else { 32 }));
    let packed = n == 3 * t - 2 && t > 2;
    let p = if packed { Profile::packed(form, t - 1, stages) } else { Profile::row(form, t - 1, n, stages) };
    let turns = number("approve", if argument("turns").as_deref() == Some("yes") { 2 * t - 1 } else { 1 });
    assert!(turns == 1 || turns == 2 * t - 1, "2T - 1 holders approve");
    let p = p.and_then(|p| p.approved_by(if turns > 1 { t - 1 } else { 0 })).expect("a row");
    let sealed = argument("guards").as_deref() == Some("yes");
    #[cfg(feature = "sealed")]
    let p = if sealed { p.with_seals() } else { p };
    assert!(cfg!(feature = "sealed") || !sealed, "the form needs its feature");
    let (keccak, dealt) = (argument("streams").as_deref() == Some("keccak"), argument("keygen").is_some());
    let (long, ahead) = (if keccak { Long::Keccak } else { Long::Aes }, argument("ahead").is_none());
    let form = if keccak { "keccak" } else { "aes" };
    assert!(argument("streams").is_none_or(|s| s == form), "streams from AES or Keccak");
    let named = |batch: usize| {
        let setting = Setting::new(t, n, p.f)
            .with("stages", stages)
            .with("batch", batch)
            .with_text("streams", form)
            .with_text("keygen", if dealt { "dealt" } else { "run" })
            .with_text("ahead", if ahead { "yes" } else { "no" });
        let setting = if packed { setting.with("slots", p.slots) } else { setting };
        let setting = if turns > 1 { setting.with("approve", turns) } else { setting };
        if sealed { setting.with_text("guards", "yes") } else { setting }
    };
    let setting = named(size);
    let (batches, runs) = (number("batches", batches), number("runs", if bench::quick() { 1 } else { 2 }));
    let (mut steady, mut fills, mut firsts, mut used) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut pool, mut length) = (0, 0);
    // Among many holders each step of a batch is long, so that no party runs alone first.
    let short = || if n > 17 { Meter::new(n).with_long_steps() } else { Meter::new(n) };
    for run in 0..runs as u64 {
        let (mut m, seeds) = (Meter::new(n), Seeds::Run(run));
        let mut w = if dealt {
            World::dealt(&p, long, seeds)
        } else {
            World::generated(&mut m, &p, long, seeds).expect("a key")
        };
        w.coordinator.look_ahead = ahead;
        w.take_turn(0);
        m.store(w.stored);
        // First signatures, each from an empty pool.
        for _ in 0..number("firsts", if bench::quick() { 1 } else { 64 / n }) {
            let mut first = short();
            length = w.sign(&mut first, b"", b"first", SMALL).expect("a signature").len();
            firsts.push(first);
            w.afresh();
        }
        let (mut sum, mut signed) = ([0; 3], 0u64);
        for turn in 0..turns {
            w.take_turn(turn);
            let mut fill = short();
            w.last = u64::MAX;
            w.batch(&mut fill, size).expect("a batch");
            fills.push(fill);
            pool = w.parties.iter().map(|p| p.held_bytes()).max().unwrap();
            // The count ends when the pool is full again, in the middle of a signature.
            let before = w.coordinator.counts;
            w.last = w.batches + batches.div_ceil(turns) as u64;
            while w.batches < w.last {
                match w.sign(&mut m, b"", &signed.to_le_bytes(), size) {
                    Ok(_) => signed += 1,
                    Err(why) => assert_eq!(why, Fail::Empty),
                }
            }
            w.parties.iter_mut().for_each(|p| p.withdraw());
            let of = |c: &Counts| [c.started + c.void, c.blocks + stages as u64 * c.void, c.nonces];
            (0..3).for_each(|i| sum[i] += of(&w.coordinator.counts)[i] - of(&before)[i]);
        }
        used.push((sum, signed));
        steady.push(m);
    }
    let all = bench::rows(design, &setting, &steady);
    all.iter().filter(|r| !r.what.ends_with("-first")).for_each(Row::print);
    let small = bench::rows(design, &named(SMALL), &firsts);
    small.iter().filter(|r| r.what.ends_with("-first")).for_each(Row::print);
    let mean =
        |what: &str, unit, each: Vec<(f64, u64)>| Row::mean(design, &setting, what, unit, &each).print();
    let per = |i: usize, scale: f64| used.iter().map(|u| (u.0[i] as f64 / scale, u.1)).collect();
    mean("attempts-used", "count", per(0, 1.0));
    mean("cores-used", "count", per(1, stages as f64));
    mean("nonces-used", "count", per(2, 1.0));
    let fill =
        |of: &dyn Fn(&harness::meter::Tally) -> f64| fills.iter().map(|m| (of(m.of(Offline)), 1)).collect();
    mean("bytes-fill", "B", fill(&|x| most(&x.sent)));
    mean("in-bytes-fill", "B", fill(&|x| most(&x.received)));
    mean("coordinator-bytes-fill", "B", fill(&|x| x.received.iter().sum::<u64>() as f64));
    mean("rounds-fill", "count", fill(&|x| x.rounds as f64));
    let median = |what: &str, times: Vec<(f64, u64)>| Row::median(design, &setting, what, &times).print();
    median("cpu-party-fill", fill(&|x| x.cpu.iter().copied().fold(0.0, f64::max)));
    median("cpu-coordinator-fill", fill(&|x| x.coordinator_cpu));
    median("wall-fill", fill(&|x| x.wall));
    let sent = |m: &Meter, i: usize| (m.of(Offline).sent[i] + m.of(Online).sent[i]) as f64;
    if turns == 1 || packed {
        mean("bytes-later-helper", "B", steady.iter().zip(&used).map(|(m, u)| (sent(m, 0), u.1)).collect());
    }
    Row::exact(design, &setting, "verify-bytes", length, "B").print();
    Row::exact(design, &setting, "store-pool", pool, "B").print();
}

fn main() {
    // T, N and the batches of a run.
    let cells =
        [(2, 3, 24), (3, 5, 24), (5, 9, 16), (7, 13, 10), (9, 17, 5), (3, 7, 24), (4, 10, 16), (5, 13, 16)];
    let mut all = cells.map(|c| (c.0, c.1)).to_vec();
    // This cell takes hours of processor time, and runs only when it is named.
    all.extend(std::env::args().any(|a| a == "9-of-25").then_some((9, 25)));
    for (t, n) in bench::cells(&all) {
        let batches =
            if bench::quick() { 2 } else { cells.iter().find(|c| (c.0, c.1) == (t, n)).map_or(1, |c| c.2) };
        for (form, name) in [(Form::Exact, "exact"), (Form::Coarse, "coarse")] {
            if argument("form").is_none_or(|f| f == name) {
                cell(form, t, n, batches);
            }
        }
    }
}
