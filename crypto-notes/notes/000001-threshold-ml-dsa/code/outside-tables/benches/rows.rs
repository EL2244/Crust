//! Benchmark rows: bytes, rounds and processor time, each signature checked by the stock verifiers. The rows count the
//! steady state over whole batches, with one set of signers. The usual rows take the busiest of all parties.
//! Rows with a role count the busiest signer, or the mean over helpers. First signatures run batches and lists of three
//! on short circuits, each after an enrolment, which also has rows of its own, and their rows go over the turns that
//! these signatures meet (bytes as a mean, time as a median). The row store-pool is the most that a signer has in memory
//! after a batch, packed, without names and marks, and store with no role is the greater of a helper's store and a
//! signer's with this pool. The cells 2-of-3 and 7-of-10, and committees above 13 helpers, run when they are named.
//! cargo bench -p outside-tables --bench rows [-- quick | T-of-N ...] [helpers=M] [h=H] [width=K] [early=1]
//! [length=K] [attempts=K] [batches=B] [firsts=F] [runs=R] [streams=aes|keccak] [circuits=short]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, World};
use harness::meter::Phase::{Offline, Online};
use harness::meter::Tally;
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};
use mldsa::Set::MlDsa65;
use outside_tables::coordinator::Schedule;
use outside_tables::profile::Profile;
use seed_engine::keys::Long;

const DESIGN: &str = "outside-tables";

fn argument(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(name)?.strip_prefix('=').map(String::from))
}

fn number(name: &str, or: usize) -> usize {
    argument(name).map_or(or, |v| v.parse().expect("a number"))
}

/// Signs until a batch is wanted after the last one, keeps the last message and signature, and gives their count.
fn sign_all(w: &mut World, m: &mut Meter, last: &mut (u64, Vec<u8>)) -> u64 {
    (0u64..)
        .find(|i| match w.sign(m, w.signers(0), &i.to_le_bytes()) {
            Ok(sig) => {
                *last = (*i, sig);
                false
            }
            Err(why) => why == Fail::Stop || panic!("{why:?}"),
        })
        .unwrap()
}

fn cell(p: Profile, (width, early): (usize, bool), batches: usize) {
    let (n, quick, length) = (p.parties(), bench::quick(), number("length", 6));
    let (keccak, short) =
        (argument("streams").as_deref() == Some("keccak"), argument("circuits").as_deref() == Some("short"));
    let (long, mut rows) = (if keccak { Long::Keccak } else { Long::Aes }, vec![Vec::new(); 18]);
    let size =
        number("attempts", if quick { 12 } else { p.slots() * (36.0 / p.slots() as f64).round() as usize });
    let under = |(width, early, length, size, short): (usize, bool, usize, usize, bool)| {
        Setting::new(p.t, p.n, p.t - 1)
            .with("helpers", p.m)
            .with("h", p.h)
            .with("width", width)
            .with("early", early as usize)
            .with("length", length)
            .with("batch", size)
            .with("slots", p.slots())
            .with_text("circuits", if short { "short" } else { "deep" })
            .with_text("streams", if keccak { "keccak" } else { "aes" })
            .with_text("keygen", "run")
    };
    let (setting, mut stored) = (under((width, early, length, size, short)), [0; 2]);
    let (mut firsts, mut made, mut steady, mut key) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut last = (0u64, Vec::new());
    // From 20 helpers on, most steps of the helpers are long, so no first party of a new step runs alone.
    let meter = || if p.m > 19 { Meter::new(n).with_long_steps() } else { Meter::new(n) };
    for run in 0..number("runs", if quick || p.m > 16 { 1 } else { 2 }) as u64 {
        let mut keygen = meter();
        let mut w = World::made(&mut keygen, &p, long, Seeds::Run(run));
        made.push(keygen);
        let mut enrol = meter();
        enrol.begin(Offline);
        w.enrol(&mut enrol, w.signers(0)).unwrap();
        (w.size, w.short) = (3, true);
        w.coordinator.reschedule(Schedule { width: 3, early: false, length: 3, least: 1 }).unwrap();
        for _ in 0..number(
            "firsts",
            if early {
                0
            } else if quick {
                1
            } else {
                4
            },
        ) {
            let mut first = meter();
            w.enrol_again(&mut first, w.signers(0)).unwrap();
            w.sign(&mut first, w.signers(0), b"first").unwrap();
            firsts.push(first);
            w.discard();
        }
        (w.size, w.short, w.last) = (length + 2, short, w.batches + 1);
        w.coordinator.reschedule(Schedule { width, early, length, least: length }).unwrap();
        sign_all(&mut w, &mut meter(), &mut last);
        let (mut m, before, batches) = (meter(), w.coordinator.counts, number("batches", batches));
        (w.size, w.last, w.pool) = (size, w.batches + batches as u64, 0);
        let signed = sign_all(&mut w, &mut m, &mut last);
        let now = w.coordinator.counts;
        let (tested, passed) = (now.tested - before.tested, now.passed - before.passed);
        let both = |of: &dyn Fn(&Tally, usize) -> f64, i| of(m.of(Offline), i) + of(m.of(Online), i);
        let helper =
            |of: &dyn Fn(&Tally, usize) -> f64| (0..p.m).map(|i| both(of, i)).sum::<f64>() / p.m as f64;
        let signer = |of: &dyn Fn(&Tally, usize) -> f64| (p.m..n).map(|i| both(of, i)).fold(0.0, f64::max);
        let values = [
            ((now.spent[0] - before.spent[0]) as f64, signed),
            (tested as f64, signed),
            ((now.spent[1] - before.spent[1]) as f64, signed),
            ((now.lists - before.lists) as f64, signed),
            (passed as f64, tested),
            (signed as f64, passed),
            (helper(&|t, i| t.sent[i] as f64), (batches * size) as u64),
            (helper(&|t, i| t.sent[i] as f64), signed),
            (helper(&|t, i| t.received[i] as f64), signed),
            (signer(&|t, i| t.sent[i] as f64), signed),
            (signer(&|t, i| t.received[i] as f64), signed),
            (helper(&|t, i| t.cpu[i]), signed),
            (signer(&|t, i| t.cpu[i]), signed),
            (w.pool as f64, 1),
            (*enrol.of(Offline).sent.iter().max().unwrap() as f64, 1),
            (enrol.of(Offline).rounds as f64, 1),
            (enrol.of(Offline).cpu.iter().copied().fold(0.0, f64::max), 1),
            (enrol.of(Offline).coordinator_cpu, 1),
        ];
        values.iter().zip(&mut rows).for_each(|(x, row)| row.push(*x));
        m.store(w.stored[0].max(w.stored[1] + w.pool));
        stored = w.stored;
        key = w.record.group().pk().to_vec();
        steady.push(m);
    }
    let counts = ["attempts-used", "attempts", "kits-used", "lists", "test-rate", "format-rate"];
    counts.iter().zip(&rows).for_each(|(what, x)| Row::mean(DESIGN, &setting, what, "count", x).print());
    let roles = ["helper", "signer"].map(|role| setting.clone().with_text("role", role));
    Row::mean(DESIGN, &roles[0], "bytes-attempt", "B", &rows[6]).print();
    for (i, role) in roles.iter().enumerate() {
        Row::mean(DESIGN, role, "bytes-later", "B", &rows[7 + 2 * i]).print();
        Row::mean(DESIGN, role, "in-bytes-later", "B", &rows[8 + 2 * i]).print();
        Row::median(DESIGN, role, "cpu-party", &rows[11 + i]).print();
        Row::exact(DESIGN, role, "store", stored[i], "B").print();
    }
    Row::mean(DESIGN, &roles[1], "store-pool", "B", &rows[13]).print();
    Row::mean(DESIGN, &setting, "bytes-enrol", "B", &rows[14]).print();
    Row::mean(DESIGN, &setting, "rounds-enrol", "count", &rows[15]).print();
    Row::median(DESIGN, &setting, "cpu-party-enrol", &rows[16]).print();
    Row::median(DESIGN, &setting, "cpu-coordinator-enrol", &rows[17]).print();
    let show = |meters: &[Meter], keep: &dyn Fn(&str) -> bool| {
        bench::rows(DESIGN, &setting, meters).iter().filter(|r| keep(&r.what)).for_each(Row::print)
    };
    show(&steady, &|what| !what.ends_with("-first"));
    show(&made, &|_| true);
    let verify = || assert!(mldsa::verify::verify(MlDsa65, &key, b"", &last.0.to_le_bytes(), &last.1));
    Row::exact(DESIGN, &setting, "verify-bytes", last.1.len(), "B").print();
    Row::time(DESIGN, &setting, "verify-time", verify).print();
    if !firsts.is_empty() {
        let rows = bench::rows(DESIGN, &under((3, false, 3, 3, true)), &firsts);
        rows.iter().filter(|r| r.what.ends_with("-first")).for_each(Row::print);
    }
}

fn main() {
    // Helpers, h and the batches of a run. Other committees run when they are named.
    let usual = [(3, 1, 4), (4, 1, 6), (7, 2, 6), (10, 3, 6), (13, 4, 6)];
    let named = argument("helpers").map(|_| [(number("helpers", 0), number("h", 0), 1)]);
    let committees = named.as_ref().map_or(&usual[..if bench::quick() { 1 } else { 5 }], |x| &x[..]);
    let schedules = [(number("width", 2), number("early", 0) == 1), (0, true)];
    let all = [(3, 5), (17, 25), (2, 3), (7, 10)];
    let any = std::env::args().skip(1).any(|a| a.contains("-of-"));
    for (t, n) in bench::cells(&all[..if any { 4 } else { 2 }]) {
        for &(m, h, batches) in committees {
            for &schedule in &schedules[..if argument("width").is_some() { 1 } else { 2 }] {
                cell(
                    Profile::row(m, h, n, t).expect("helpers=M h=H name a row of the specification"),
                    schedule,
                    if bench::quick() { 1 } else { batches },
                );
            }
        }
    }
}
