//! Benchmark rows: bytes, rounds and processor time of signing through the coordinator, each signature checked by the
//! stock verifiers. Keys come from key generation up to 19 parties. At 17 of 25 they are dealt and checked on the
//! signer set in use, unless keygen=run is named, which takes 7 GB for each of METER_THREADS parties. A run makes pools
//! of about 1,000 attempts and signs until each is used up, one block at a time. A stock of blocks is committed before
//! each message, and a commitment past it counts as online. Two blocks keep the mean at about five rounds. The row store
//! is what a party keeps on disk, store-pool a ready pool with its stock in memory, store-stock the bytes that the stock
//! adds, cpu-party-load the work to load a signer set from the store, and runs-keygen the runs for a key that passes its
//! check. The rounds of a pool stand in rounds-pool.
//! cargo bench -p pingo --bench rows [-- quick | T-of-N ...] [active=T'] [block=K] [pool=ATTEMPTS] [pools=P]
//! [runs=R] [stock=BLOCKS] [coins=dealt] [keygen=run | dealt] [ahead=yes] [form=bound | late]
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::keys::Made;
use common::{Fail, Source, bound};
use harness::meter::Phase::{Keygen, Offline, Online};
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench, stock};
use pingo::bound::Form;
use pingo::engine::Layout;
use pingo::key::Key;
use pingo::{keygen, params};
use std::sync::Arc;

const DESIGN: &str = "pingo";

#[global_allocator]
static COUNT: common::stock::Count = common::stock::Count;

/// The counts of a run's first pool, its signatures and calls, the mean bytes that a signer sent and received, the bytes
/// of a ready pool with its stock, and the blocks that ended at a refusal.
type Extra = (harness::meter::Tally, u64, u64, f64, f64, usize, u64);

fn argument(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(name)?.strip_prefix('=').map(String::from))
}

/// Key generation, run again while a key fails its check, and then each signer's key for the set, with the processor
/// time of the slowest load and the count of runs.
fn generate(
    m: &mut Meter,
    row: &params::Row,
    set: &[usize],
    seeds: Seeds,
) -> (Made, Vec<Arc<Key>>, f64, u64) {
    let make = |run| Some((common::keys::make(m, row, seeds, run).ok()?, run + 1));
    let (mut made, runs) = (0..8).find_map(make).expect("a key");
    let mut load = Meter::new(row.n).with_long_steps();
    load.begin(Keygen);
    let keys = load.local(set, &mut made.stores, |_, s| Arc::new(s.key(set).expect("a key for the set")));
    (made, keys, load.of(Keygen).cpu.iter().copied().fold(0.0, f64::max), runs)
}

fn main() {
    let number = |name| argument(name).map(|v| v.parse::<usize>().expect("a number"));
    let dealt = argument("coins").as_deref() == Some("dealt");
    let ahead = argument("ahead").is_some();
    let form = argument("form").filter(|f| f == "bound" || f == "late");
    let (bound, kind) =
        (form.is_some(), if form.as_deref() == Some("late") { Form::Late } else { Form::Bound });
    // T, N, the active signers, the attempts of a block that give about five rounds, the runs and the pools of a run.
    let cells = [
        (5, 7, 3, 3, 4, 1),
        (7, 10, 4, 6, 8, 1),
        (9, 13, 7, 6, 4, 1),
        (13, 19, 13, 7, 2, 2),
        (17, 25, 17, 10, 2, 2),
    ];
    let chosen = bench::cells(&cells.map(|c| (c.0, c.1)));
    if chosen.is_empty() {
        eprintln!("pingo has the cells 5-of-7, 7-of-10, 9-of-13, 13-of-19 and 17-of-25");
    }
    for (t, n) in chosen {
        let cell = cells.iter().find(|c| (c.0, c.1) == (t, n)).unwrap();
        let row = params::row(t, n, number("active").unwrap_or(cell.2)).expect("a row");
        let attempts = number("block").unwrap_or(cell.3);
        let size = number("pool").unwrap_or(if bench::quick() { 30 } else { 1000 });
        let layout = Layout { blocks: size.div_ceil(attempts), attempts };
        let stock = number("stock").unwrap_or(2).max(1);
        let generated = argument("keygen").map_or(n <= 19, |how| how == "run");
        let setting = Setting::new(t, n, row.f)
            .with("active", row.active)
            .with("block", attempts)
            .with("pool", layout.blocks * attempts)
            .with("stock", stock)
            .with_text("coins", if dealt { "dealt" } else { "engine" })
            .with_text("keygen", if generated { "run" } else { "dealt" })
            .with_text("ahead", if ahead { "yes" } else { "no" });
        let setting = match &form {
            Some(name) => setting.with_text("form", name),
            None => setting,
        };
        // At 17 of 25 one generated key serves all pools.
        let counts = if generated && n > 19 { (1, cell.4 * cell.5) } else { (cell.4, cell.5) };
        let runs = number("runs").unwrap_or(if bench::quick() { 1 } else { counts.0 });
        let pools = number("pools").unwrap_or(if bench::quick() { 1 } else { counts.1 });
        let (mut meters, mut extra, mut loads, mut tries) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (mut made, mut last, mut stocks) = (None, None, Vec::new());
        for r in 0..runs {
            let (mut m, seeds, set): (_, _, Vec<usize>) =
                (Meter::new(n), Seeds::Run(r as u64), (0..t).collect());
            if n > 19 {
                m = m.with_long_steps();
            }
            let (mut keys, mut bound_keys) = (Vec::new(), Vec::new());
            if !generated {
                keys = common::dealt(&row, &set, seeds).1;
                bound_keys = bound::bind_as(&keys, kind);
            } else if bound {
                let make =
                    |run| Some((common::keys::make_bound(&mut m, &row, kind, seeds, run).ok()?.1, run + 1));
                let (mut stores, tried) = (0..8).find_map(make).expect("a key");
                tries.push((tried as f64, 1));
                let mut load = Meter::new(n).with_long_steps();
                bound_keys = load.local(&set, &mut stores, |_, s| s.key(&set).expect("a key for the set"));
            } else {
                let (all, own, load, tried) = generate(&mut m, &row, &set, seeds);
                loads.push((load, 1));
                tries.push((tried as f64, 1));
                made = Some((all.description, all.group.kid, all.record, all.certificate));
                keys = own;
            }
            let source = if dealt { Source::Dealer } else { Source::Engine };
            let (mut pool, mut signed, mut calls, mut stored, mut refused) = (None, 0, 0, 0, 0);
            // The runs of both forms have the same fields and calls.
            macro_rules! serve {
                ($run:expr, $pk:expr) => {{
                    let mut run = $run.expect("a pool");
                    (run.ahead, run.strict, run.stock.size) = (ahead, false, stock);
                    let ready = run.stored;
                    pool.get_or_insert_with(|| m.of(Offline).clone());
                    loop {
                        let message = format!("message {signed}");
                        match run.sign(&mut m, b"", message.as_bytes()) {
                            Ok(sig) => {
                                signed += 1;
                                last = Some(($pk.clone(), message, sig));
                            }
                            Err(Fail::Exhausted) => break,
                            Err(why) => panic!("{why:?}"),
                        }
                    }
                    (calls, refused, stored) =
                        (calls + run.calls, refused + run.refused, stored.max(run.stored));
                    stocks.push(((run.stored - ready) as f64, 1));
                }};
            }
            for p in 0..pools as u64 {
                if bound {
                    let run = bound::pool(&mut m, &bound_keys, layout, source, seeds, p, false);
                    serve!(run, bound_keys[0].group().values().public.pk);
                } else {
                    let run = common::pool(&mut m, &keys, layout, source, seeds, p, &|_, _| {});
                    serve!(run, keys[0].group().public.pk);
                }
            }
            let all = |of: &dyn Fn(&harness::meter::Tally) -> f64| of(m.of(Offline)) + of(m.of(Online));
            let sent = all(&|x| x.sent.iter().sum::<u64>() as f64) / t as f64;
            let received = all(&|x| x.received.iter().sum::<u64>() as f64) / t as f64;
            extra.push((pool.expect("a pool"), signed, calls, sent, received, stored, refused));
            meters.push(m);
        }
        // The mean over pools and blocks together would name the rounds of neither.
        let rows = bench::rows(DESIGN, &setting, &meters);
        rows.iter().filter(|r| r.what != "rounds-offline").for_each(Row::print);
        let mean = |what, unit, of: &dyn Fn(&Extra) -> (f64, u64)| {
            Row::mean(DESIGN, &setting, what, unit, &extra.iter().map(of).collect::<Vec<_>>()).print();
        };
        let most = |v: &[u64]| v.iter().copied().max().unwrap_or(0) as f64;
        mean("bytes-later-mean", "B", &|x| (x.3, x.1));
        mean("in-bytes-later-mean", "B", &|x| (x.4, x.1));
        mean("format-success", "count", &|x| (x.1 as f64, x.2));
        mean("attempts-used", "count", &|x| ((pools * layout.blocks * attempts) as f64, x.1));
        mean("bytes-pool", "B", &|x| (most(&x.0.sent), 1));
        mean("in-bytes-pool", "B", &|x| (most(&x.0.received), 1));
        mean("rounds-pool", "count", &|x| (x.0.rounds as f64, 1));
        mean("store-pool", "B", &|x| (x.5 as f64, 1));
        mean("blocks-refused", "count", &|x| (x.6 as f64, x.1));
        Row::mean(DESIGN, &setting, "store-stock", "B", &stocks).print();
        if generated {
            Row::mean(DESIGN, &setting, "runs-keygen", "count", &tries).print();
        }
        let times: Vec<_> = extra.iter().map(|x| (x.0.cpu.iter().copied().fold(0.0, f64::max), 1)).collect();
        Row::median(DESIGN, &setting, "cpu-party-pool", &times).print();
        let (pk, message, sig) = last.expect("a signature");
        let verify = || stock::ml_dsa(&pk, b"", message.as_bytes(), &sig);
        assert!(verify());
        Row::exact(DESIGN, &setting, "verify-bytes", sig.len(), "B").print();
        Row::time(DESIGN, &setting, "verify-time", verify).print();
        // A verifier that meets a new key reads its record and certificate against the description that it holds.
        if let Some((description, kid, record, certificate)) = made {
            let first = || keygen::verify(&description, &kid, &record, &certificate).is_ok() && verify();
            assert!(first());
            let bytes = record.len() + certificate.len() + sig.len();
            Row::exact(DESIGN, &setting, "verify-bytes-first", bytes, "B").print();
            Row::time(DESIGN, &setting, "verify-time-first", first).print();
            Row::median(DESIGN, &setting, "cpu-party-load", &loads).print();
        }
    }
}
