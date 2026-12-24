//! Benchmark rows: bytes, rounds and processor time of signing through the coordinator, each signature checked by the
//! stock verifiers. A cell T-of-N has T = f + 1 approvers, who change with each signature, among N holders. A run
//! generates a key, makes pools of about 1,000 attempts and signs until each is used up, one block at a time. On teams
//! and on pairs and a triangle each pool has other active signers, and on teams the idle seats go to the holders with
//! the fewest turns. A stock of blocks is committed before each message, and a commitment past it counts as online. Two
//! blocks keep the mean at about five rounds. The row store is what a party keeps on disk, store-pool a ready pool with
//! its stock in memory, store-stock the bytes that the stock adds, cpu-party-load the work to load a signer set from the
//! store, and runs-keygen the runs for a key that passes its check. The rounds of a pool stand in rounds-pool.
//! cargo bench -p glaze-helped --bench rows [-- quick | T-of-N ...] [key=ramp | teams | triangle | stock] [active=T']
//! [block=K] [pool=ATTEMPTS] [pools=P] [runs=R] [approvers=T0] [ahead=yes] [form=online | plain | coin] [series=M]
//! [stock=BLOCKS]
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

#[path = "forms/ahead.rs"]
mod ahead;

use common::{Fail, Source, Task, keys};
use glaze_helped::rows::Kind::{Ramp, Teams, Triangle};
use glaze_helped::rows::{Plan, find};
use glaze_helped::{Layout, keygen};
use harness::meter::Phase::{Keygen, Offline, Online};
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench, stock};
use std::sync::Arc;

const DESIGN: &str = "pingo-wider-check";

#[global_allocator]
static COUNT: common::stock::Count = common::stock::Count;

/// The counts of a run's first pool, its signatures and calls, the mean bytes that a holder sent and received, the
/// bytes of a ready pool with its stock, and the blocks that ended at a refusal.
type Extra = (harness::meter::Tally, u64, u64, f64, f64, usize, u64);

fn argument(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(name)?.strip_prefix('=').map(String::from))
}

fn main() {
    let form = argument("form");
    if form.as_deref().is_none_or(|f| f == "online") {
        online();
    }
    for (name, coin) in [("plain", false), ("coin", true)] {
        if form.as_deref().is_none_or(|f| f == name) {
            ahead::rows(coin);
        }
    }
}

fn online() {
    let number = |name| argument(name).map(|v| v.parse::<usize>().expect("a number"));
    let ahead = argument("ahead").as_deref() == Some("yes");
    // The key, f + 1, N, the active signers, the attempts of a block that give about five rounds, the runs and the
    // pools of a run. The first line of a cell serves unless key or active names another. On teams the most turns of
    // a holder lie within 3% of the mean at these counts of pools.
    let lines = [
        ("ramp", 3, 5, 3, 3, 4, 1),
        ("triangle", 3, 5, 3, 3, 2, 6),
        ("stock", 3, 5, 3, 4, 2, 6),
        ("triangle", 4, 7, 4, 4, 2, 6),
        ("ramp", 4, 7, 4, 5, 4, 1),
        ("stock", 4, 7, 4, 7, 2, 6),
        ("ramp", 5, 9, 7, 4, 8, 1),
        ("ramp", 5, 9, 5, 9, 4, 1),
        ("ramp", 5, 9, 9, 3, 4, 1),
        ("triangle", 5, 9, 5, 6, 2, 6),
        ("stock", 5, 9, 5, 12, 2, 6),
        ("ramp", 6, 11, 9, 5, 4, 1),
        ("triangle", 6, 11, 6, 8, 2, 6),
        ("ramp", 7, 13, 13, 5, 2, 2),
        ("triangle", 7, 13, 7, 12, 1, 6),
        ("stock", 7, 13, 7, 30, 1, 6),
        ("ramp", 9, 17, 17, 7, 2, 1),
        ("teams", 5, 25, 6, 4, 1, 36),
        ("teams", 7, 19, 9, 5, 1, 16),
        ("teams", 9, 25, 12, 7, 1, 10),
    ];
    let mut cells = lines.map(|c| (c.1, c.2)).to_vec();
    cells.dedup();
    // The longest cell runs only if it is named.
    cells.retain(|&c| c != (9, 25) || std::env::args().any(|a| a == "9-of-25"));
    for (t, n) in bench::cells(&cells) {
        let fits = |c: &&(&str, usize, usize, usize, usize, usize, usize)| {
            let named = argument("key").is_none_or(|k| k == c.0) && number("active").is_none_or(|a| a == c.3);
            (c.1, c.2) == (t, n) && named
        };
        let line = lines.iter().find(fits).expect("a key and an active count that this cell has");
        let kind = [Ramp, Teams, Triangle][["ramp", "teams"].iter().position(|k| *k == line.0).unwrap_or(2)];
        let row = find(kind, line.0 == "stock", n, line.3).expect("a row");
        let approvers = number("approvers").unwrap_or(t);
        let plan = Plan::new(&row, approvers, &keys::lists(&row)).expect("a plan");
        let attempts = number("block").unwrap_or(line.4);
        let size = number("pool").unwrap_or(if bench::quick() { 30 } else { 1000 });
        let layout = Layout { blocks: size.div_ceil(attempts), attempts };
        let runs = number("runs").unwrap_or(if bench::quick() { 1 } else { line.5 });
        let pools = number("pools").unwrap_or(if bench::quick() { 1 } else { line.6 });
        let stock = number("stock").unwrap_or(2).max(1);
        let setting = Setting::new(t, n, row.base.f)
            .with_text("key", line.0)
            .with("signers", row.base.t)
            .with("active", row.base.active)
            .with("approvers", approvers)
            .with("block", attempts)
            .with("pool", layout.count())
            .with("pools", pools)
            .with("stock", stock)
            .with_text("ahead", if ahead { "yes" } else { "no" });
        let (mut meters, mut extra, mut loads, mut last) = (Vec::new(), Vec::new(), Vec::new(), None);
        let (mut tries, mut stocks) = (Vec::new(), Vec::new());
        for r in 0..runs {
            let (mut m, seeds) = (Meter::new(n), Seeds::Run(r as u64));
            let (mut made, tried) = keys::counted(&mut m, &plan, seeds);
            tries.push((tried as f64, 1));
            let (mut pool, mut signed, mut calls, mut stored, mut refused) = (None, 0, 0, 0, 0);
            for (p, (set, active)) in keys::turns(&plan, pools).into_iter().enumerate() {
                let (order, mut load) = (made.group.places(&set, &active).expect("places"), Meter::new(n));
                load.begin(Keygen);
                let own = load
                    .local(&order, &mut made.stores, |_, s| Arc::new(s.key(&set, &active).expect("a key")));
                loads.push((load.of(Keygen).cpu.iter().copied().fold(0.0, f64::max), 1));
                let run = common::pool(&mut m, &own, layout, Source::Engine, seeds, p as u64, &|_, _| {});
                let mut run = run.expect("a pool");
                (run.ahead, run.strict, run.stock.size) = (ahead, false, stock);
                let ready = run.stored;
                pool.get_or_insert_with(|| m.of(Offline).clone());
                loop {
                    let message = format!("message {signed}");
                    let approvers = (0..approvers).map(|a| 1 << ((signed as usize + a) % n)).sum();
                    let task = Task { approvers, stores: &made.stores, ctx: b"", msg: message.as_bytes() };
                    match run.sign(&mut m, task) {
                        Ok(sig) => {
                            signed += 1;
                            last = Some((message, sig));
                        }
                        Err(Fail::Exhausted) => break,
                        Err(why) => panic!("{why:?}"),
                    }
                }
                (calls, refused, stored) = (calls + run.calls, refused + run.refused, stored.max(run.stored));
                stocks.push(((run.stored - ready) as f64, 1));
            }
            let all = |of: &dyn Fn(&harness::meter::Tally) -> f64| of(m.of(Offline)) + of(m.of(Online));
            let sent = all(&|x| x.sent.iter().sum::<u64>() as f64) / n as f64;
            let received = all(&|x| x.received.iter().sum::<u64>() as f64) / n as f64;
            extra.push((pool.expect("a pool"), signed, calls, sent, received, stored, refused));
            meters.push((m, made));
        }
        let (meters, mut made): (Vec<_>, Vec<_>) = meters.into_iter().unzip();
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
        mean("attempts-used", "count", &|x| ((pools * layout.count()) as f64, x.1));
        mean("bytes-pool", "B", &|x| (most(&x.0.sent), 1));
        mean("in-bytes-pool", "B", &|x| (most(&x.0.received), 1));
        mean("rounds-pool", "count", &|x| (x.0.rounds as f64, 1));
        mean("store-pool", "B", &|x| (x.5 as f64, 1));
        mean("blocks-refused", "count", &|x| (x.6 as f64, x.1));
        Row::mean(DESIGN, &setting, "store-stock", "B", &stocks).print();
        Row::mean(DESIGN, &setting, "runs-keygen", "count", &tries).print();
        let times: Vec<_> = extra.iter().map(|x| (x.0.cpu.iter().copied().fold(0.0, f64::max), 1)).collect();
        Row::median(DESIGN, &setting, "cpu-party-pool", &times).print();
        Row::median(DESIGN, &setting, "cpu-party-load", &loads).print();
        let ((message, sig), made) = (last.expect("a signature"), made.pop().expect("a run"));
        let verify = || stock::ml_dsa(&made.group.public.pk, b"", message.as_bytes(), &sig);
        assert!(verify());
        Row::exact(DESIGN, &setting, "verify-bytes", sig.len(), "B").print();
        Row::time(DESIGN, &setting, "verify-time", verify).print();
        // A verifier that meets a new key reads its record and certificate against the description that it holds.
        let first = || {
            keygen::verify(&made.description, &made.group.kid, &made.record, &made.certificate).is_ok()
                && verify()
        };
        assert!(first());
        let bytes = made.record.len() + made.certificate.len() + sig.len();
        Row::exact(DESIGN, &setting, "verify-bytes-first", bytes, "B").print();
        Row::time(DESIGN, &setting, "verify-time-first", first).print();
    }
}
