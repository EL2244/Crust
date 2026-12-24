//! Rows with helpers ahead. A run generates a key, makes a pool for f + 1 signers and f helpers, and signs until it is
//! used up. Where more holders can help, pools with other helpers follow until all have helped equally often. A stock
//! of blocks in different series is committed before each message, and a commitment past it counts as online. Three
//! blocks are the least that keep the mean at about ten rounds at 5 of 9 under the secret coin. The rows that end in
//! -signer and -helper give the busiest party of each role.
use crate::argument;
use crate::common::{Fail, Source, ahead, keys};
use glaze_helped::ahead::Shape;
use glaze_helped::rows::{self, Kind};
use harness::meter::Phase::{Keygen, Offline, Online};
use harness::meter::Tally;
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench, stock};
use std::sync::Arc;

const DESIGN: &str = "pingo-helpers-ahead";

/// The key, f + 1, N, attempts of a block and blocks of a series for seven to ten rounds in the plain form and nine to
/// eleven under the secret coin, the attempts of a pool and the runs.
type Line = (&'static str, usize, usize, [usize; 2], [usize; 2], usize, usize);

const LINES: [Line; 17] = [
    ("ramp", 3, 5, [2, 6], [2, 4], 1000, 4),
    ("triangle", 3, 5, [1, 11], [1, 7], 1000, 4),
    ("stock", 3, 5, [2, 8], [2, 4], 1000, 4),
    ("ramp", 4, 7, [2, 10], [2, 6], 1000, 4),
    ("triangle", 4, 7, [2, 8], [2, 4], 1000, 4),
    ("stock", 4, 7, [3, 8], [3, 5], 1000, 4),
    ("ramp", 5, 9, [4, 7], [4, 4], 1000, 4),
    ("triangle", 5, 9, [3, 7], [3, 4], 1000, 4),
    ("stock", 5, 9, [5, 7], [5, 4], 1000, 4),
    ("ramp", 6, 11, [6, 8], [6, 4], 1000, 4),
    ("triangle", 6, 11, [4, 8], [4, 4], 1000, 4),
    ("ramp", 5, 13, [4, 8], [4, 4], 1000, 2),
    ("ramp", 7, 13, [10, 7], [10, 3], 4000, 1),
    ("triangle", 7, 13, [5, 8], [5, 4], 4000, 1),
    ("stock", 7, 13, [12, 6], [13, 3], 4000, 1),
    ("triangle", 9, 17, [9, 8], [10, 3], 4000, 1),
    ("stock", 9, 17, [31, 3], [31, 2], 4000, 1),
];

/// Prints the rows of one form for the chosen cells, on the first key of each cell unless key names another.
pub fn rows(coin: bool) {
    let number = |name| argument(name).map(|v| v.parse::<usize>().expect("a number"));
    let mut cells = LINES.map(|c| (c.1, c.2)).to_vec();
    cells.dedup();
    // With no cell named, the rows end at 11 holders.
    cells.retain(|c| c.1 <= 11 || std::env::args().any(|a| a == format!("{}-of-{}", c.0, c.1)));
    for (t, n) in bench::cells(&cells) {
        let fits = |c: &&Line| (c.1, c.2) == (t, n) && argument("key").is_none_or(|k| k == c.0);
        let Some(line) = LINES.iter().find(fits) else { continue };
        let kind = if line.0 == "ramp" { Kind::Ramp } else { Kind::Triangle };
        let named =
            |r: &rows::Row| (r.kind, r.stock, r.base.n, r.base.active) == (kind, line.0 == "stock", n, t);
        let plan = ahead::plan(&rows::ahead().into_iter().find(named).expect("a row"));
        let [attempts, blocks] = if coin { line.4 } else { line.3 };
        let (attempts, blocks) = (number("block").unwrap_or(attempts), number("series").unwrap_or(blocks));
        let size = number("pool").unwrap_or(if bench::quick() { 40 } else { line.5 });
        let shape = Shape { coin, series: size.div_ceil(attempts * blocks), blocks, attempts };
        let stock = number("stock").unwrap_or(3).max(1);
        let early = argument("ahead").as_deref() == Some("yes");
        let setting = Setting::new(t, n, t - 1)
            .with_text("key", line.0)
            .with_text("form", if coin { "coin" } else { "plain" })
            .with("block", attempts)
            .with("series", blocks)
            .with("pool", shape.layout().count())
            .with("stock", stock)
            .with_text("ahead", if early { "yes" } else { "no" });
        let runs = number("runs").unwrap_or(if bench::quick() { 1 } else { line.6 });
        let (sets, signers) = ahead::helpers(&plan);
        let (mut meters, mut extra, mut loads, mut last) = (Vec::new(), Vec::new(), Vec::new(), None);
        let (mut tries, mut stocks) = (Vec::new(), Vec::new());
        for r in 0..runs {
            let (mut m, seeds) = (Meter::new(n), Seeds::Run(r as u64));
            let (mut made, tried) = keys::counted(&mut m, &plan, seeds);
            tries.push((tried as f64, 1));
            let (mut pool, mut signed, mut calls, mut used, mut stored, mut refused) = (None, 0, 0, 0, 0, 0);
            for (p, set) in sets.iter().enumerate() {
                let (order, mut load) = (made.group.places(set, &signers).expect("places"), Meter::new(n));
                load.begin(Keygen);
                let own = load
                    .local(&order, &mut made.stores, |_, s| Arc::new(s.key(set, &signers).expect("a key")));
                loads.push((load.of(Keygen).cpu.iter().copied().fold(0.0, f64::max), 1));
                let run = ahead::pool(&mut m, &own, shape, Source::Engine, seeds, p as u64, &|_, _| {});
                let mut run = run.expect("a pool");
                (run.ahead, run.strict, run.stock.size) = (early, false, stock);
                let ready = run.stored;
                pool.get_or_insert_with(|| m.of(Offline).clone());
                loop {
                    let message = format!("message {signed}");
                    match run.sign(&mut m, b"", message.as_bytes()) {
                        Ok(sig) => {
                            signed += 1;
                            last = Some((made.group.public.pk.clone(), message, sig));
                        }
                        Err(Fail::Exhausted) => break,
                        Err(why) => panic!("{why:?}"),
                    }
                }
                (calls, used, refused) = (calls + run.calls, used + run.used, refused + run.refused);
                stored = stored.max(run.stored);
                stocks.push(((run.stored - ready) as f64, 1));
            }
            extra.push((pool.expect("a pool"), signed, calls, used, stored, refused));
            meters.push(m);
        }
        let rows = bench::rows(DESIGN, &setting, &meters);
        rows.iter().filter(|r| r.what != "rounds-offline").for_each(Row::print);
        let mean = |what: &str, unit, of: &dyn Fn(usize) -> (f64, u64)| {
            Row::mean(DESIGN, &setting, what, unit, &(0..runs).map(of).collect::<Vec<_>>()).print();
        };
        let helpers: Vec<usize> = (0..n).filter(|i| !signers.contains(i)).collect();
        for (role, who) in [("signer", &signers), ("helper", &helpers)] {
            let most = |of: &dyn Fn(usize) -> f64| who.iter().map(|&i| of(i)).fold(0.0, f64::max);
            let both = |r: usize, of: &dyn Fn(&Tally, usize) -> f64| {
                (most(&|i| of(meters[r].of(Offline), i) + of(meters[r].of(Online), i)), extra[r].1)
            };
            mean(&format!("bytes-later-{role}"), "B", &|r| both(r, &|x, i| x.sent[i] as f64));
            mean(&format!("in-bytes-later-{role}"), "B", &|r| both(r, &|x, i| x.received[i] as f64));
            mean(&format!("bytes-pool-{role}"), "B", &|r| (most(&|i| extra[r].0.sent[i] as f64), 1));
            mean(&format!("in-bytes-pool-{role}"), "B", &|r| (most(&|i| extra[r].0.received[i] as f64), 1));
            let cpu: Vec<_> = (0..runs).map(|r| both(r, &|x, i| x.cpu[i])).collect();
            Row::median(DESIGN, &setting, &format!("cpu-{role}"), &cpu).print();
        }
        mean("format-success", "count", &|r| (extra[r].1 as f64, extra[r].2));
        mean("attempts-used", "count", &|r| (extra[r].3 as f64, extra[r].1));
        mean("attempts-prepared", "count", &|r| ((sets.len() * shape.layout().count()) as f64, extra[r].1));
        mean("series-used", "count", &|r| ((sets.len() * shape.series) as f64, extra[r].1));
        mean("rounds-pool", "count", &|r| (extra[r].0.rounds as f64, 1));
        mean("store-pool", "B", &|r| (extra[r].4 as f64, 1));
        mean("blocks-refused", "count", &|r| (extra[r].5 as f64, extra[r].1));
        Row::mean(DESIGN, &setting, "store-stock", "B", &stocks).print();
        Row::mean(DESIGN, &setting, "runs-keygen", "count", &tries).print();
        Row::median(DESIGN, &setting, "cpu-party-load", &loads).print();
        let (pk, message, sig) = last.expect("a signature");
        let verify = || stock::ml_dsa(&pk, b"", message.as_bytes(), &sig);
        assert!(verify());
        Row::exact(DESIGN, &setting, "verify-bytes", sig.len(), "B").print();
        Row::time(DESIGN, &setting, "verify-time", verify).print();
    }
}
