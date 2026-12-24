//! Benchmark rows on dealt masks, in the form of benches/rows.rs: 13 of 25, or with quick a small row that no proof lists.
//! cargo bench -p glaze-helped --bench dealt [-- quick | 13-of-25] [a=A] [cell=BITS] [block=K] [pool=ATTEMPTS]
//! [pools=P] [runs=R] [stock=BLOCKS] [coins=dealt] [ahead=yes]
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, Source, dealt, keys};
use glaze_helped::{Layout, keygen};
use harness::meter::Phase::{Keygen, Offline, Online};
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench, stock};
use std::sync::Arc;

const DESIGN: &str = "glaze-dealt-check";

#[global_allocator]
static COUNT: common::stock::Count = common::stock::Count;

/// The counts of a run's first pool, its signatures and calls, the mean bytes that a holder sent and received, the
/// bytes of a ready pool with its stock, and the blocks that ended at a refusal.
type Extra = (harness::meter::Tally, u64, u64, f64, f64, usize, u64);

fn argument(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(name)?.strip_prefix('=').map(String::from))
}

fn main() {
    let number = |name| argument(name).map(|v| v.parse::<usize>().expect("a number"));
    let (ahead, quick) = (argument("ahead").as_deref() == Some("yes"), bench::quick());
    let source = if argument("coins").as_deref() == Some("dealt") { Source::Dealer } else { Source::Engine };
    if !quick && bench::cells(&[(13, 25)]).is_empty() {
        return;
    }
    let n = if quick { 5 } else { 25 };
    let (a, cell) = (number("a").unwrap_or(if quick { 1 } else { 4 }), number("cell").unwrap_or(11));
    let plan = dealt::plan(n, cell as u32, a);
    let attempts = number("block").unwrap_or(if quick { 3 } else { 10 });
    let size = number("pool").unwrap_or(if quick { 30 } else { 1000 });
    let layout = Layout { blocks: size.div_ceil(attempts), attempts };
    let stock = number("stock").unwrap_or(2).max(1);
    let setting = Setting::new(n / 2 + 1, n, n / 2)
        .with("receivers", a)
        .with("cell", cell)
        .with("block", attempts)
        .with("pool", layout.count())
        .with("stock", stock)
        .with_text("coins", if source == Source::Engine { "engine" } else { "dealt" })
        .with_text("ahead", if ahead { "yes" } else { "no" });
    let (runs, pools) = (number("runs").unwrap_or(1), number("pools").unwrap_or(1));
    let (mut meters, mut extra, mut loads, mut last) = (Vec::new(), Vec::new(), Vec::new(), None);
    let (mut tries, mut stocks) = (Vec::new(), Vec::new());
    for r in 0..runs {
        let (mut m, seeds, all): (_, _, Vec<usize>) = (Meter::new(n), Seeds::Run(r as u64), (0..n).collect());
        let (mut made, tried) = keys::counted(&mut m, &plan, seeds);
        tries.push((tried as f64, 1));
        let mut load = Meter::new(n);
        load.begin(Keygen);
        let own = load.local(&all, &mut made.stores, |_, s| Arc::new(s.dealt_key().expect("a key")));
        loads.push((load.of(Keygen).cpu.iter().copied().fold(0.0, f64::max), 1));
        let (mut pool, mut signed, mut calls, mut stored, mut refused) = (None, 0, 0, 0, 0);
        for p in 0..pools {
            let mut run =
                dealt::pool(&mut m, &own, layout, source, seeds, p as u64, &|_, _| {}).expect("a pool");
            (run.ahead, run.strict, run.stock.size) = (ahead, false, stock);
            let ready = run.stored;
            pool.get_or_insert_with(|| m.of(Offline).clone());
            loop {
                let message = format!("message {signed}");
                let approvers = (0..n / 2 + 1).map(|j| 1 << ((signed as usize + j) % n)).sum();
                match run.sign(&mut m, approvers, b"", message.as_bytes()) {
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
        let both = |of: &dyn Fn(&harness::meter::Tally) -> f64| of(m.of(Offline)) + of(m.of(Online));
        let sent = both(&|x| x.sent.iter().sum::<u64>() as f64) / n as f64;
        let received = both(&|x| x.received.iter().sum::<u64>() as f64) / n as f64;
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
    let first = || {
        keygen::verify(&made.description, &made.group.kid, &made.record, &made.certificate).is_ok()
            && verify()
    };
    assert!(first());
    let bytes = made.record.len() + made.certificate.len() + sig.len();
    Row::exact(DESIGN, &setting, "verify-bytes-first", bytes, "B").print();
    Row::time(DESIGN, &setting, "verify-time-first", first).print();
}
