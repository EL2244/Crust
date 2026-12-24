//! Benchmark rows: bytes, rounds and processor time, each signature checked by the stock verifiers. The rows count the
//! steady state over whole batches, from one moment at which the pool is too small for a list to a later one, with one
//! set of signers. First signatures run batches and lists of three on short circuits, under a setting of their own. Key
//! generation includes the four rounds of a set-up on ML-KEM keys, and with fixed signers the second set-up and the move.
//! From 20 holders on, with no covering, a run makes one first signature. The row store-pool is the most that a holder
//! has in memory after a batch, packed. A holder that does not sign keeps a batch whole until all its items are spent.
//! cargo bench -p frazil --bench rows [-- quick | T-of-N ...] [rounds=2|3] [width=K] [ahead=K] [length=K]
//! [attempts=K] [batches=B] [firsts=F] [runs=R] [streams=aes|keccak|whitened] [circuits=short] [degree=D]
//! [approval=late] [guards=all|named]. With late approval further rows part the online work at the approval. A quick
//! run takes both ways. guards picks the sealed form, which needs the feature sealed and takes no whitened streams.
//! [levers=all|LETTERS] [index=first] need the feature levers, where the letters are among d, h, a, y and i.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, World};
use frazil::coordinator::Schedule;
use frazil::profile::{Form, Profile};
use harness::meter::Phase::{Offline, Online};
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};
use mldsa::Set::MlDsa65;
use seed_engine::keys::Long;

fn argument(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(name)?.strip_prefix('=').map(String::from))
}

fn number(name: &str, or: usize) -> usize {
    argument(name).map_or(or, |v| v.parse().expect("a number"))
}

/// Signs until a batch is wanted after the last one, keeps the last message and signature, and gives their count.
fn sign_all(w: &mut World, m: &mut Meter, last: &mut (u64, Vec<u8>)) -> u64 {
    (0u64..)
        .find(|i| match w.sign(m, w.signers(0), b"", &i.to_le_bytes()) {
            Ok(sig) => {
                *last = (*i, sig);
                false
            }
            Err(why) => why == Fail::Stop || panic!("{why:?}"),
        })
        .unwrap()
}

fn cell(p: Profile, batches: usize) {
    let (n, quick, usual) = (p.n, bench::quick(), common::schedule(&p));
    let width = number("width", usual.width);
    let (ahead, length) = (number("ahead", width), number("length", 3 * width));
    let (keccak, short) = (argument("streams").as_deref() == Some("keccak"), argument("circuits").is_some());
    let (long, streams) = if keccak { (Long::Keccak, "keccak") } else { (Long::Aes, "aes") };
    #[cfg(feature = "whitened")]
    let (long, streams) = if argument("streams").as_deref() == Some("whitened") {
        (Long::Whitened, "whitened")
    } else {
        (long, streams)
    };
    let (mut rows, mut pool) = (vec![Vec::new(); 14], 0);
    let size =
        number("attempts", if quick { 12 } else { p.slots * (36.0 / p.slots as f64).round() as usize });
    let under = |x: Schedule, size: usize, short: bool| {
        let mut setting = Setting::new(p.t, n, p.cheaters)
            .with("rounds", 2 + (p.form == Form::Three) as usize)
            .with("width", x.width)
            .with("ahead", x.ahead * (p.form == Form::Three) as usize)
            .with("length", x.length)
            .with("batch", size)
            .with("slots", p.slots)
            .with_text("circuits", if short { "short" } else { "deep" })
            .with_text("streams", streams)
            .with_text("keygen", "run");
        if p.f != p.cheaters {
            setting = setting.with("degree", p.f);
        }
        if let Some(word) = argument("guards") {
            setting = setting.with_text("guards", &word);
        }
        if let Some(word) = argument("levers") {
            let index = argument("index").unwrap_or("last".into());
            setting = setting.with_text("levers", &word).with_text("index", &index);
        }
        setting
    };
    let design = match (p.late, argument("guards"), argument("levers")) {
        (_, _, Some(_)) => "frazil-levers",
        (_, Some(_), _) => "frazil-sealed",
        (true, _, _) => "frazil-late",
        _ => "frazil",
    };
    // In a list of three no more masks ride ahead than the first step leaves positions.
    let cold = Schedule { width: width.min(3), ahead: ahead.min(3 - width.min(3)), length: 3, least: 1 };
    let warm = Schedule { width, ahead, length, least: length };
    let setting = under(warm, size, short);
    let (mut firsts, mut made, mut steady, mut key) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut last = (0u64, Vec::new());
    // From 20 holders on, with no covering, steps that expand seeds are long. A batch's salt step is short.
    let meter = || if n > 19 && p.f == p.cheaters { Meter::new(n).with_long_steps() } else { Meter::new(n) };
    for run in 0..number("runs", if quick || n > 16 { 1 } else { 2 }) as u64 {
        let mut keygen = meter();
        let mut w = World::with_no_dealer(&mut keygen, &p, long, Seeds::Run(run));
        made.push(keygen);
        #[cfg(feature = "levers")]
        if argument("index").inspect(|word| assert_eq!(word, "first")).is_some() {
            w = w.index_first();
        }
        (w.size, w.short, w.counted) = (3, true, true);
        w.coordinator.reschedule(cold).unwrap();
        for _ in 0..number("firsts", if quick || (n > 19 && p.f == p.cheaters) { 1 } else { 8 }) {
            let mut first = meter();
            w.sign(&mut first, w.signers(0), b"", b"first").unwrap();
            firsts.push(first);
            w.discard();
        }
        (w.size, w.short, w.last) = (length + width, short, w.batches + 1);
        w.coordinator.reschedule(warm).unwrap();
        sign_all(&mut w, &mut meter(), &mut last);
        let (mut m, before, batches) = (meter(), w.coordinator.counts, number("batches", batches));
        (w.size, w.last, w.announced, w.pool) = (size, w.batches + batches as u64, (0, 0), 0);
        w.approved = m.of(Online).clone();
        let signed = sign_all(&mut w, &mut m, &mut last);
        let (now, most) = (w.coordinator.counts, m.of(Offline).sent.iter().max().unwrap());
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
            (w.announced.0 as f64, signed),
            (w.announced.1 as f64, signed),
            (w.approved.rounds as f64, signed),
            (*w.approved.sent.iter().max().unwrap() as f64, signed),
            (w.approved.cpu.iter().fold(0.0, |most, x| x.max(most)), signed),
            (w.approved.wall, signed),
        ];
        values.iter().zip(&mut rows).for_each(|(x, row)| row.push(*x));
        m.store(w.stored);
        // A holder that keeps items and does not sign comes to hold two whole batches, so a run of one makes a second off the meter.
        if batches < 2 {
            w.fill(&mut meter()).unwrap();
        }
        pool = pool.max(w.pool);
        key = w.pk();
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
        ("rounds-announced", "count"),
        ("bytes-announced", "B"),
        ("rounds-approved", "count"),
        ("bytes-approved", "B"),
    ];
    let shown = names.iter().zip(&rows).take(if p.late { 12 } else { 8 });
    shown.for_each(|((what, unit), x)| Row::mean(design, &setting, what, unit, x).print());
    if p.late {
        Row::median(design, &setting, "cpu-party-approved", &rows[12]).print();
        Row::median(design, &setting, "wall-approved", &rows[13]).print();
    }
    let show = |setting: &Setting, meters: &[Meter], keep: &dyn Fn(&str) -> bool| {
        bench::rows(design, setting, meters).iter().filter(|r| keep(&r.what)).for_each(Row::print)
    };
    show(&setting, &steady, &|what| !what.ends_with("-first"));
    show(&setting, &made, &|_| true);
    Row::exact(design, &setting, "store-pool", pool, "B").print();
    let verify = || assert!(mldsa::verify::verify(MlDsa65, &key, b"", &last.0.to_le_bytes(), &last.1));
    Row::exact(design, &setting, "verify-bytes", last.1.len(), "B").print();
    Row::time(design, &setting, "verify-time", verify).print();
    if !firsts.is_empty() {
        show(&under(cold, 3, true), &firsts, &|what| what.ends_with("-first"));
    }
}

/// The profile under the guards that are asked for.
fn guarded(p: Profile) -> Profile {
    let Some(_word) = argument("guards") else { return p };
    #[cfg(feature = "sealed")]
    {
        use frazil::sealed::Guards;
        assert!(_word == "all" || _word == "named");
        p.with_guards(if _word == "all" { Guards::All } else { Guards::Signers(0) })
    }
    #[cfg(not(feature = "sealed"))]
    panic!("guards need the feature sealed")
}

/// The profile with the levers that are asked for.
fn levered(p: Profile) -> Profile {
    let asked = argument("levers");
    assert!(asked.is_some() || argument("index").is_none(), "index=first needs the lever i");
    let Some(_word) = asked else { return p };
    assert!(!_word.is_empty() && argument("approval").is_none(), "name levers, with no late approval");
    #[cfg(feature = "levers")]
    {
        let bits = _word.chars().map(|c| "dhayi".find(c).map_or(32, |i| 1 << i)).fold(0, |s, x| s | x);
        let out = if _word == "all" { p.with_all_levers() } else { p.with_levers(bits) };
        let first = argument("index").is_some() && !out.pulls(frazil::levers::INDEX);
        assert!(out.valid() || p.late, "this row does not admit these levers");
        assert!(!first, "index=first needs the lever i");
        out
    }
    #[cfg(not(feature = "levers"))]
    panic!("levers need their feature")
}

fn main() {
    // T, N, f and the batches of a run. The cells from 17 of 25 on run only when they are named.
    let cells = [
        (3, 4, 1, 12),
        (5, 7, 2, 12),
        (7, 10, 3, 12),
        (9, 13, 4, 12),
        (13, 19, 6, 4),
        (17, 25, 8, 1),
        (3, 3, 1, 4),
        (5, 5, 2, 4),
        (9, 9, 4, 4),
        (13, 13, 6, 2),
        (17, 17, 8, 2),
        (7, 9, 3, 4),
        (5, 9, 3, 4),
        (21, 25, 10, 4),
        (17, 19, 8, 2),
        (17, 21, 8, 1),
        (17, 23, 8, 1),
    ];
    let asked = argument("approval").inspect(|word| assert_eq!(word, "late")).is_some();
    let named = std::env::args().skip(1).any(|a| a.contains("-of-"));
    let all: Vec<_> = cells[..if named { cells.len() } else { 5 }].iter().map(|c| (c.0, c.1)).collect();
    for (t, n) in bench::cells(&all) {
        let c = cells.iter().find(|c| (c.0, c.1) == (t, n)).unwrap();
        for (form, rounds) in [(Form::Three, 3), (Form::Two, 2)] {
            for late in [false, true] {
                if number("rounds", rounds) == rounds && (late == asked || (late && bench::quick())) {
                    let d = number("degree", c.2);
                    let batches = if bench::quick() { 1 } else { c.3 + 3 * (d != c.2) as usize };
                    let p = Profile::row(form, t, n, d).expect("a row").with_late_approval(late);
                    let p = levered(guarded(p));
                    if p.valid() && !(late && argument("guards").is_some()) {
                        cell(p, batches);
                    } else {
                        eprintln!("{t} of {n}: no such sealed profile, or no rows with late approval");
                    }
                }
            }
        }
    }
}
