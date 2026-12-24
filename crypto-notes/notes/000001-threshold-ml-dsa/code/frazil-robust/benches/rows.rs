//! Benchmark rows: bytes, rounds and processor time, each signature checked by the stock verifiers. The rows count the
//! steady state over whole batches, from one moment at which the pool is too small for a list to a later one. First
//! signatures run small batches on short circuits, under a setting of their own. The row store-pool counts the items
//! of the fullest holder after a batch, as if packed, and cpu-party-mean-online is a mean over the signers.
//! cargo bench -p frazil-robust --bench rows [-- quick | T-of-N ...] [out=K] [audited=K] [width=K] [ahead=K]
//! [length=K] [attempts=K] [batches=B] [firsts=F] [runs=R] [streams=aes|keccak] [circuits=short] [disputes=none]
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use frazil_robust::coordinator::Schedule;
use frazil_robust::letter;
use harness::meter::Phase::{Offline, Online};
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};
use mldsa::Set::MlDsa65;
use seed_engine::keys::Long;

const DESIGN: &str = "frazil-robust";
const MEAN: &str = "cpu-party-mean-online";

fn argument(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(name)?.strip_prefix('=').map(String::from))
}

fn number(name: &str, or: usize) -> usize {
    argument(name).map_or(or, |v| v.parse().expect("a number"))
}

/// Signs until a batch is wanted after the last one, keeps the last message and signature, and gives their count.
fn sign_all(w: &mut World, m: &mut Meter, last: &mut (u64, Vec<u8>)) -> u64 {
    (0u64..).find(|i| w.sign(m, b"", &i.to_le_bytes()).map(|sig| *last = (*i, sig)).is_none()).unwrap()
}

/// Among more than 19 holders nearly all steps are long, so no holder runs a new step alone first.
fn meter(n: usize) -> Meter {
    if n > 19 { Meter::new(n).with_long_steps() } else { Meter::new(n) }
}

/// The mean time after the message, over the parties that send in this phase.
fn of_signers(m: &Meter) -> f64 {
    let t = m.of(Online);
    let times: Vec<_> = t.cpu.iter().zip(&t.sent).filter(|x| *x.1 > 0).map(|x| *x.0).collect();
    times.iter().sum::<f64>() / times.len() as f64
}

fn cell(f: usize, out: usize, batches: usize) {
    let (n, quick, slots, audited) = (3 * f + 1, bench::quick(), f + 1 - out, number("audited", 1));
    let width = number("width", 3);
    let (ahead, length) = (number("ahead", width), number("length", 3 * width));
    let (keccak, short) = (argument("streams").as_deref() == Some("keccak"), argument("circuits").is_some());
    let (long, mut rows) = (if keccak { Long::Keccak } else { Long::Aes }, vec![Vec::new(); 8]);
    let size = number("attempts", if quick { 12 } else { slots * (36.0 / slots as f64).round() as usize });
    let under = |s: &Schedule, size: usize, short: bool| {
        Setting::new(2 * f + 1, n, f)
            .with("out", out)
            .with("audited", audited)
            .with("width", s.width)
            .with("ahead", s.ahead)
            .with("length", s.length)
            .with("batch", size)
            .with("slots", slots)
            .with_text("circuits", if short { "short" } else { "deep" })
            .with_text("streams", if keccak { "keccak" } else { "aes" })
            .with_text("keygen", "run")
    };
    let (small, later) = (
        Schedule { width: 3, ahead: 0, length: 3, least: 1 },
        Schedule { width, ahead, length, least: length },
    );
    let setting = under(&later, size, short);
    let (mut firsts, mut made, mut steady, mut key) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut last, mut pool, mut means) = ((0u64, Vec::new()), 0, Vec::new());
    for run in 0..number("runs", if quick || n > 16 { 1 } else { 2 }) as u64 {
        let mut keygen = meter(n);
        let mut w = World::made(&mut keygen, f, long, Seeds::Run(run));
        w.choose(|c| (c.preparers, c.audited) = (c.preparers >> out, audited));
        made.push(keygen);
        (w.size, w.short) = (3 + audited, true);
        w.coordinator.reschedule(small).unwrap();
        for _ in 0..number("firsts", if quick { 1 } else { 8 }) {
            let mut first = meter(n);
            w.sign(&mut first, b"", b"first").unwrap();
            firsts.push(first);
            w.discard();
        }
        (w.size, w.short, w.last) = (length + width + audited, short, w.batches + 1);
        w.coordinator.reschedule(later).unwrap();
        sign_all(&mut w, &mut meter(n), &mut last);
        let (mut m, before, batches) = (meter(n), w.coordinator.counts(), number("batches", batches));
        (w.size, w.last, w.pooled) = (size, w.batches + batches as u64, 0);
        let signed = sign_all(&mut w, &mut m, &mut last);
        let (now, most) = (w.coordinator.counts(), m.of(Offline).sent.iter().max().unwrap());
        let (tested, passed) = (now.tested - before.tested, now.passed - before.passed);
        let values = [
            (*most as f64, (batches * size) as u64),
            ((now.spent[0] - before.spent[0]) as f64, signed),
            (tested as f64, signed),
            ((now.bodies - before.bodies) as f64, signed),
            ((now.spent[1] - before.spent[1]) as f64, signed),
            ((now.lists - before.lists) as f64, signed),
            (passed as f64, tested),
            (signed as f64, passed),
        ];
        values.iter().zip(&mut rows).for_each(|(x, row)| row.push(*x));
        m.store(w.stored);
        // A preparer that does not sign holds two whole batches, so a run of one batch makes a second one off the meter.
        if batches < 2 && out < f {
            w.batch(&mut meter(n));
        }
        pool = w.pooled.max(pool);
        means.push((of_signers(&m), signed));
        key = w.parties[0].group().pk().to_vec();
        steady.push(m);
    }
    let names = [
        ("bytes-attempt", "B"),
        ("attempts-used", "count"),
        ("attempts", "count"),
        ("bodies", "count"),
        ("kits-used", "count"),
        ("lists", "count"),
        ("test-rate", "count"),
        ("format-rate", "count"),
    ];
    names.iter().zip(&rows).for_each(|((what, unit), x)| Row::mean(DESIGN, &setting, what, unit, x).print());
    let show = |setting: &Setting, meters: &[Meter], keep: &dyn Fn(&str) -> bool| {
        bench::rows(DESIGN, setting, meters).iter().filter(|r| keep(&r.what)).for_each(Row::print)
    };
    show(&setting, &steady, &|what| !what.ends_with("-first") && what != MEAN);
    Row::median(DESIGN, &setting, MEAN, &means).print();
    Row::exact(DESIGN, &setting, "store-pool", pool, "B").print();
    show(&setting, &made, &|_| true);
    let verify = || assert!(mldsa::verify::verify(MlDsa65, &key, b"", &last.0.to_le_bytes(), &last.1));
    Row::exact(DESIGN, &setting, "verify-bytes", last.1.len(), "B").print();
    Row::time(DESIGN, &setting, "verify-time", verify).print();
    if !firsts.is_empty() {
        show(&under(&small, 3 + audited, true), &firsts, &|what| what.ends_with("-first"));
    }
}

/// The rounds from kind 14 on after one lie of holder 1, among all: in a list, in the batch or in the run for u.
fn dispute(f: usize, what: &str, (kind, count): (u8, usize)) {
    let (n, mut m) = (3 * f + 1, meter(3 * f + 1));
    let mut w = World::made(&mut m, f, Long::Aes, Seeds::Run(0));
    (w.size, w.apart) = ((f + 1) * (36.0 / (f + 1) as f64).round() as usize, Some(meter(n)));
    w.lie = Some(common::once(1, kind, count, 5));
    w.batch(&mut m);
    if kind == letter::NEXT {
        w.sign(&mut m, b"", b"m").unwrap();
    }
    assert_eq!(w.coordinator.active() ^ w.p.all(), 2);
    let (setting, apart) =
        (Setting::new(2 * f + 1, n, f).with("out", 0).with("batch", w.size), w.apart.unwrap());
    let (t, most) = (apart.of(Online), |x: &[u64]| *x.iter().max().unwrap() as usize);
    Row::exact(DESIGN, &setting, &format!("bytes-{what}"), most(&t.sent), "B").print();
    Row::exact(DESIGN, &setting, &format!("in-bytes-{what}"), most(&t.received), "B").print();
    Row::exact(DESIGN, &setting, &format!("rounds-{what}"), t.rounds as usize, "count").print();
    let work = t.cpu.iter().copied().fold(0.0, f64::max);
    Row::median(DESIGN, &setting, &format!("cpu-party-{what}"), &[(work, 1)]).print();
}

fn main() {
    // f and the batches of a run. The cells from 11 of 16 on run only when they are named.
    let cells = [(1, 12), (2, 12), (3, 12), (4, 8), (5, 4), (6, 2), (7, 1), (8, 1)];
    let named = std::env::args().skip(1).any(|a| a.contains("-of-"));
    let all: Vec<_> = cells[..if named { 8 } else { 4 }].iter().map(|c| (2 * c.0 + 1, 3 * c.0 + 1)).collect();
    for (t, _) in bench::cells(&all) {
        let (f, batches) = cells[t / 2 - 1];
        let mut outs = argument("out").map_or(vec![0, 1, f], |x| vec![x.parse().expect("a number")]);
        outs.dedup();
        outs.iter().for_each(|&out| cell(f, out, if bench::quick() { 1 } else { batches }));
        if argument("disputes").is_none() {
            dispute(f, "dispute", (letter::NEXT, 2));
            dispute(f, "dead-batch", (letter::STEP, 30));
            dispute(f, "failed-run", (letter::STEP, 64));
        }
    }
}
