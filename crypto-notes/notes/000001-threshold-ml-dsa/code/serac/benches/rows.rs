//! Benchmark rows: bytes, rounds and processor time, each signature checked by the stock verifiers. The batches that
//! fill an empty pool have rows of their own. The other rows count the steady state: signing on a full pool, the
//! batches of attempts that fill it again, and nonces and kits at the mean price of all their batches. First
//! signatures come from an empty pool and small batches, which their setting names. Rows on key generation hold the
//! set-up of seeds, and those that end in key-batch leave it out. The engine refuses guards on whitened streams.
//! cargo bench -p serac --bench rows [-- quick | T-of-N ...] [stages=1|2|3] [batch=K] [nonces=K] [kits=K]
//! [batches=B] [firsts=F] [runs=R] [streams=aes|keccak|whitened] [keygen=dealt] [ahead=no] [guards=yes, under the feature sealed]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, Sizes, World, keys};
use harness::meter::Phase::{Keygen, Offline, Online};
use harness::meter::Tally;
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};
use seed_engine::keys::Long;
use serac::coordinator::{Counts, Want};
use serac::profile::{Kind, Profile};

const DESIGN: &str = "serac";

fn argument(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(name)?.strip_prefix('=').map(String::from))
}

fn number(name: &str, or: usize) -> usize {
    argument(name).map_or(or, |v| v.parse().expect("a number"))
}

/// Tallies, each with the share of it that counts.
#[derive(Clone)]
struct Sum(Vec<(Tally, f64)>);

impl Sum {
    fn of(&self, count: impl Fn(&Tally) -> f64) -> f64 {
        self.0.iter().map(|(tally, share)| count(tally) * share).sum()
    }

    fn each(&self, count: impl Fn(&Tally, usize) -> f64) -> Vec<f64> {
        (0..self.0[0].0.sent.len()).map(|j| self.of(|x| count(x, j))).collect()
    }

    fn with(&self, tally: &Tally) -> Sum {
        Sum(self.0.iter().cloned().chain([(tally.clone(), 1.0)]).collect())
    }
}

/// Among 25 holders most steps are long, so no first party runs alone.
fn meter(n: usize) -> Meter {
    if n > 19 { Meter::new(n).with_long_steps() } else { Meter::new(n) }
}

fn most(v: &[f64]) -> f64 {
    v.iter().copied().fold(0.0, f64::max)
}

/// The rows on bytes and times that the harness gives for a group of phases, from sums with their divisors.
fn costs(setting: &Setting, [bytes, time]: [&str; 2], runs: &[(Sum, u64)]) {
    let over =
        |of: &dyn Fn(&Sum) -> f64| runs.iter().map(|(sum, count)| (of(sum), *count)).collect::<Vec<_>>();
    let mean = |what: &str, of: &dyn Fn(&Sum) -> f64| {
        Row::mean(DESIGN, setting, &format!("{what}{bytes}"), "B", &over(of)).print()
    };
    let median = |what: &str, of: &dyn Fn(&Sum) -> f64| {
        Row::median(DESIGN, setting, &format!("{what}{time}"), &over(of)).print()
    };
    let cpu = |s: &Sum| s.each(|x, j| x.cpu[j]);
    mean("bytes", &|s| most(&s.each(|x, j| x.sent[j] as f64)));
    mean("in-bytes", &|s| most(&s.each(|x, j| x.received[j] as f64)));
    mean("coordinator-bytes", &|s| s.each(|x, j| x.received[j] as f64).iter().sum());
    median("cpu-party", &|s| most(&cpu(s)));
    median("cpu-party-mean", &|s| cpu(s).iter().sum::<f64>() / cpu(s).len() as f64);
    median("cpu-coordinator", &|s| s.of(|x| x.coordinator_cpu));
    median("wall", &|s| s.of(|x| x.wall));
}

/// What one run from a fresh key has counted.
struct Run {
    signed: u64,
    /// The batches of all kinds that filled the pool, and all work ahead of the messages in the steady state.
    fill: Sum,
    offline: Sum,
    /// All batches of nonces and of kits, with the items that they made.
    items: [(Tally, u64); 2],
    /// Attempts, cores, nonces and kits that served or were lost, and tests that passed.
    used: [f64; 5],
    pool: usize,
}

fn steady(w: &mut World, m: &mut Meter, sizes: Sizes, batches: usize) -> Run {
    let (n, stages, start) = (w.all.len(), w.parties[0].group().profile.cores.stages as u64, w.batches);
    let mut fill = meter(n);
    w.apart = Some([meter(n), meter(n)]);
    w.batch(&mut fill, Want::Kits, sizes[2]).expect("a pool");
    w.fill(&mut fill, Want::Attempts, sizes).expect("batches");
    let ahead = w.apart.iter().flatten().chain([&fill]).map(|x| (x.of(Offline).clone(), 1.0)).collect();
    let pool = w.parties.iter().map(|p| p.held_bytes()).max().unwrap();
    // The count ends when the pool is full again, in the middle of a signature.
    let (before, mut signed) = (w.coordinator.counts, 0u64);
    w.last = w.batches[0] + batches as u64;
    while w.batches[0] < w.last {
        match w.sign(m, b"", &signed.to_le_bytes(), sizes) {
            Ok(_) => signed += 1,
            Err(why) => assert_eq!(why, Fail::Empty(Want::Attempts)),
        }
        w.last += (signed == 0) as u64;
    }
    let of = |c: &Counts| {
        [c.started + c.void, c.stages + stages * c.void, c.nonces + c.lost.0, c.kits + c.lost.1, c.passed]
    };
    let mut used = [0, 1, 2, 3, 4].map(|i| (of(&w.coordinator.counts)[i] - of(&before)[i]) as f64);
    used[1] /= stages as f64;
    if let Some(each) = w.kits_for_a_nonce(start, sizes) {
        used[3] = used[2] * each;
    }
    let apart = w.apart.take().unwrap();
    let made = |i: usize| (w.batches[i] - start[i]) * sizes[i] as u64;
    let items = [0, 1].map(|i| (apart[i].of(Offline).clone(), made(1 + i)));
    let priced = (0..2).map(|i| (items[i].0.clone(), used[2 + i] / items[i].1 as f64));
    let offline = Sum(priced.collect()).with(m.of(Offline));
    Run { signed, fill: Sum(ahead), offline, items, used, pool }
}

fn cell(t: usize, n: usize, f: usize, batches: usize) {
    let p = Profile::row(t, n, f, number("stages", 2)).expect("a row");
    let sealed = argument("guards").inspect(|x| assert_eq!(x, "yes")).is_some();
    assert!(cfg!(feature = "sealed") || !sealed, "the sealed form lies under the feature sealed");
    #[cfg(feature = "sealed")]
    let p = if sealed { p.sealed() } else { p };
    let (slots, quick) = (p.cores.slots, bench::quick());
    let usual = if quick { [8, 4, 32] } else { [128, if slots == 1 { 32 } else { 36 / slots * slots }, 256] };
    let sizes = [number("batch", usual[0]), number("nonces", usual[1]), number("kits", usual[2])];
    let small = [6, 6.max(slots), if p.kind == Kind::First { 12 } else { 4 }];
    let (keccak, ahead) = (argument("streams").as_deref() == Some("keccak"), argument("ahead").is_none());
    let (long, form) = if keccak { (Long::Keccak, "keccak") } else { (Long::Aes, "aes") };
    #[cfg(feature = "whitened")]
    let (long, form) = if argument("streams").as_deref() == Some("whitened") {
        (Long::Whitened, "whitened")
    } else {
        (long, form)
    };
    let dealt = argument("keygen").as_deref() == Some("dealt");
    assert!(!(dealt && sealed), "the sealed form takes no dealer");
    let named = |sizes: Sizes| {
        let setting = Setting::new(t, n, f)
            .with("stages", p.cores.stages)
            .with("batch", sizes[0])
            .with("nonces", sizes[1])
            .with("kits", sizes[2])
            .with_text("streams", form)
            .with_text("keygen", if dealt { "dealt" } else { "run" })
            .with_text("ahead", if ahead { "yes" } else { "no" });
        let setting = if sealed { setting.with_text("guards", "yes") } else { setting };
        if slots > 1 { setting.with("slots", slots) } else { setting }
    };
    let setting = named(sizes);
    let (mut meters, mut runs, mut firsts, mut last) = (Vec::new(), Vec::new(), Vec::new(), None);
    let mut batch = Vec::new();
    for run in 0..number("runs", if quick || n > 16 { 1 } else { 2 }) as u64 {
        let mut m = meter(n);
        let seeds = Seeds::Run(run);
        let mut w = if dealt {
            World::dealt(&p, long, seeds)
        } else {
            let (keys, record) = keys::set_up_on_kem(&mut m, &p, long, seeds).expect("a set-up");
            let before = m.of(Keygen).clone();
            let shares = keys::generate(&mut m, &p, (&keys, &record), seeds).expect("a key");
            let w = World::counted(&mut m, shares, keys, seeds);
            batch.push((Sum(vec![(before, -1.0)]).with(m.of(Keygen)), m.of(Keygen).begun));
            w
        };
        w.coordinator.look_ahead = ahead;
        m.store(w.stored);
        for _ in 0..number("firsts", if quick || n > 16 { 1 } else { 8 }) {
            let mut first = meter(n);
            last = Some((w.pk(), w.sign(&mut first, b"", b"first", small).expect("a signature")));
            firsts.push(first);
            w.discard();
        }
        runs.push(steady(&mut w, &mut m, sizes, number("batches", batches)));
        meters.push(m);
    }
    // The meters of the runs lack the batches of nonces and kits.
    let whole = |r: &&Row| {
        r.what.contains("-online")
            || r.what.ends_with("-keygen")
            || ["accept", "store", "rounds-offline"].contains(&r.what.as_str())
    };
    bench::rows(DESIGN, &setting, &meters).iter().filter(whole).for_each(Row::print);
    let later: Vec<_> =
        runs.iter().zip(&meters).map(|(r, m)| (r.offline.with(m.of(Online)), r.signed)).collect();
    costs(&setting, ["-later", ""], &later);
    costs(&setting, ["-offline"; 2], &runs.iter().map(|r| (r.offline.clone(), r.signed)).collect::<Vec<_>>());
    costs(&setting, ["-fill"; 2], &runs.iter().map(|r| (r.fill.clone(), 1)).collect::<Vec<_>>());
    let mean = |what: &str, unit, of: &dyn Fn(usize) -> (f64, u64)| {
        Row::mean(DESIGN, &setting, what, unit, &(0..runs.len()).map(of).collect::<Vec<_>>()).print()
    };
    if !dealt {
        costs(&setting, ["-key-batch"; 2], &batch);
        mean("rounds-key-batch", "count", &|i| (batch[i].0.of(|x| x.rounds as f64), batch[i].1));
    }
    mean("rounds-fill", "count", &|i| (runs[i].fill.of(|x| x.rounds as f64), 1));
    if t < n {
        mean("bytes-later-helper", "B", &|i| {
            (most(&later[i].0.each(|x, j| x.sent[j] as f64)[..n - t]), later[i].1)
        });
    }
    for (k, item) in ["nonce", "kit"].iter().enumerate() {
        let sent = |x: &Tally| *x.sent.iter().max().unwrap() as f64;
        mean(&format!("bytes-{item}"), "B", &|i| (sent(&runs[i].items[k].0), runs[i].items[k].1));
        mean(&format!("rounds-{item}s"), "count", &|i| {
            (runs[i].items[k].0.rounds as f64, runs[i].items[k].0.begun)
        });
        let times: Vec<_> = runs.iter().map(|r| (most(&r.items[k].0.cpu), r.items[k].1)).collect();
        Row::median(DESIGN, &setting, &format!("cpu-party-{item}"), &times).print();
    }
    for (k, what) in
        ["attempts-used", "cores-used", "nonces-used", "kits-used", "tests-passed"].iter().enumerate()
    {
        mean(what, "count", &|i| (runs[i].used[k], runs[i].signed));
    }
    mean("store-pool", "B", &|i| (runs[i].pool as f64, 1));
    if let Some((pk, sig)) = last {
        let first = |r: &&Row| r.what.ends_with("-first");
        bench::rows(DESIGN, &named(small), &firsts).iter().filter(first).for_each(Row::print);
        Row::exact(DESIGN, &setting, "verify-bytes", sig.len(), "B").print();
        Row::time(DESIGN, &setting, "verify-time", || harness::stock::ml_dsa(&pk, b"", b"first", &sig))
            .print();
    }
}

fn main() {
    // T, N, f and the batches of attempts of a run.
    let cells = [
        (2, 3, 1, 6),
        (3, 5, 2, 6),
        (5, 5, 2, 6),
        (5, 9, 4, 4),
        (5, 7, 2, 8),
        (7, 10, 3, 8),
        (9, 13, 4, 6),
        (17, 25, 8, 1),
    ];
    // The last cell takes hours of processor time, and runs only when it is named.
    let named = std::env::args().any(|a| a == "17-of-25");
    let all: Vec<_> = cells.iter().filter(|c| c.1 < 25 || named).map(|c| (c.0, c.1)).collect();
    for (t, n) in bench::cells(&all) {
        let c = cells.iter().find(|c| (c.0, c.1) == (t, n)).unwrap();
        cell(t, n, c.2, if bench::quick() { 2 } else { c.3 });
    }
}
