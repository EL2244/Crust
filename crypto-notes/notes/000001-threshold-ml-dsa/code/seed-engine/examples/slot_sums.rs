//! Times of the sums over seeds at one of 25 holders with f = 8, which holds 735,471 seeds, for the paragraph on keys
//! and work in section 5 of proofs/seed-engine-packed.md. Streams come from AES, points lie over GF(256), and keys
//! are dealt. Each time is the processor time of one thread that runs alone, as the median of five runs.
//!
//! 1. A bit, a value modulo 16 and a residue modulo q: the time for three runs of the reader less that for one. This
//!    code reads two bytes of a stream for a value modulo 16.
//! 2. The step that draws the blinds and sends Verdict, at five holders of a batch with one row in each slot.
//! 3. The draws of the ring form in section 3 of proofs/cores.md on 1,536 places: three values for a place of a core,
//!    and two for a place of an attempt, of which one is also summed modulo q.
//!
//! "The count" takes bits at the rate of calc/variants/_cores.py, and calc/variants/seed_packed_work.py prints what it
//! charges. With the flags of the benchmarks, in about five minutes on 16 cores and 3 GB:
//! RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false" cargo run --release
//! -p seed-engine --example slot_sums
#[path = "../tests/common/mod.rs"]
mod common;

use common::rings::{Bare, flat};
use common::{Moves, Turn, ask, batch, dealt};
use harness::meter::{Meter, To, all, thread_time};
use harness::seed::Seeds;
use seed_engine::Abort;
use seed_engine::draw::outside;
use seed_engine::keys::{Keys, Terms, sets};
use seed_engine::long::Reader;
use seed_engine::program::{Family, Form, Parties, Plan, Program, Ring};
use seed_engine::relay::Relay;
use seed_engine::run::Run;

const RUNS: usize = 5;
const SEEDS: Seeds = Seeds::Run(0);
/// Bits a second in the count.
const RATE: f64 = 7.0e9 * 8.0 / 1.5;

/// The median, the least and the greatest.
fn spread(mut times: Vec<f64>) -> [f64; 3] {
    times.sort_by(f64::total_cmp);
    [times[times.len() / 2], times[0], times[times.len() - 1]]
}

/// The seeds of holder 0.
fn held(terms: &Terms) -> f64 {
    sets(terms.n, terms.f, 1).len() as f64
}

/// Seconds for one value and one seed, from draws of one and of three times this count.
fn each(keys: &Keys, parties: Parties, ring: Ring, count: usize) -> [f64; 3] {
    let plan = |count| {
        let mut p = Program::new(&keys.terms, parties);
        p.turn_to(keys.terms.slots - 1);
        p.source(Family::All, ring, count);
        p.outside().expect("a plan")
    };
    let (short, long) = (plan(count), plan(3 * count));
    let time = |plan: &Plan, name: usize| thread_time(|| outside(keys, plan, &[name as u8; 64])).1;
    let per = (2 * count) as f64 * held(&keys.terms);
    spread((0..RUNS).map(|i| (time(&long, 2 * i) - time(&short, 2 * i + 1)) / per).collect())
}

/// One row in each slot: a product of bits, or a square modulo 16 under the check ring GR(16, 256).
fn rows(terms: &Terms, parties: Parties, ring: bool) -> Plan {
    let mut p = Program::new(terms, parties);
    p.check_ring(4);
    for s in 0..terms.slots {
        p.turn_to(s);
        if ring {
            let x = p.source(Family::All, Ring::Z(4), 64);
            p.open(Form::product(x, x, Some(x)), parties.preparers, 0);
        } else {
            let [a, b] = [0; 2].map(|_| p.source(Family::All, Ring::Bit, 64));
            p.keep(Form::product(a, b, None), parties.preparers, 0);
        }
    }
    p.finish().expect("a plan")
}

/// An honest batch that all must pass, and the seconds of the last message at the first holders.
fn verdict(keys: &[Keys], plan: &Plan, number: u64) -> [f64; 3] {
    let (mut m, ids, mut times) = (Meter::new(keys.len()).with_long_steps(), plan.targets(), Vec::new());
    let (salts, request) = ask(&mut m, keys, plan, SEEDS, number).expect("salts");
    let mut relay = Relay::new(plan.clone(), &request.name(b""));
    let start = |i: usize, salt, _: &[u8]| Run::start(&keys[i], salt, &request, b"", plan.clone());
    let mut next = all(m.round_by_value(&ids, salts, To::All(&[]), start)).expect("Join");
    let step = |i: usize, mut run: Run, reply: &[u8]| {
        run.take(&keys[i], reply)?;
        let message = run.send(&keys[i])?;
        Ok::<_, Abort>((run, message))
    };
    for round in 0..=plan.rounds() {
        let (mut runs, sent): (Vec<_>, Vec<_>) = next.into_iter().unzip();
        let replies = relay.round(&sent).expect("replies");
        let alone = if round == plan.rounds() { RUNS } else { 0 };
        let rest = runs.split_off(alone);
        next = Vec::new();
        for (i, run) in runs.into_iter().enumerate() {
            let (done, time) = thread_time(|| step(i, run, &replies[i]));
            next.push(done.expect("a step"));
            times.push(time);
        }
        let others = m.round_by_value(&ids[alone..], rest, To::Each(&replies[alone..]), step);
        next.extend(all(others).expect("a step"));
    }
    let (runs, sent): (Vec<_>, Vec<_>) = next.into_iter().unzip();
    assert!(runs.iter().all(Run::waits_for_verdict));
    let replies = relay.round(&sent).expect("replies");
    assert!(runs.into_iter().zip(&replies).all(|(mut run, reply)| run.finish(reply).is_ok()));
    spread(times)
}

/// Among seven on three slots these programs pass at all holders, and at none after a false reply in round 1.
fn control() {
    let (terms, parties) = flat(7, 2, 3);
    let keys = dealt(&terms, SEEDS);
    for ring in [false, true] {
        let passed = |flip: u8| {
            let mut lie =
                |turn: Turn| turn.replies.iter_mut().for_each(|r| r[0] ^= flip * (turn.step == 1) as u8);
            let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
            let play = Bare(rows(&terms, parties, ring));
            batch(&mut Meter::new(7), &keys, &play, SEEDS, flip as u64, moves).passed(&[0, 1, 2, 3, 4, 5, 6])
        };
        assert_eq!((passed(0), passed(2)), (7, 0));
    }
    println!("control: among seven all pass, and none after a false reply, in both check rings");
}

fn main() {
    println!(
        "built for AVX2: {}, for AVX-512: {}",
        cfg!(target_feature = "avx2"),
        cfg!(target_feature = "avx512f")
    );
    control();
    let (mut draws, mut blinds, seeds) = ([[0.0; 3]; 3], Vec::new(), held(&flat(25, 8, 9).0));
    for slots in [9, 1] {
        let (terms, parties) = flat(25, 8, slots);
        let keys = dealt(&terms, SEEDS);
        if slots == 9 {
            let reader = Reader::new(terms.long);
            let (words, strings) = (reader.chunk(false), reader.chunk(true));
            draws = [(Ring::Bit, 128 * words), (Ring::Z(4), 8 * strings), (Ring::Residue, 4 * strings)]
                .map(|(ring, count)| each(&keys[0], parties, ring, count));
        }
        blinds.push([false, true].map(|ring| verdict(&keys, &rows(&terms, parties, ring), ring as u64)));
    }
    let show =
        |x: [f64; 3], unit: f64| format!("{:.3} ({:.3} to {:.3})", x[0] * unit, x[1] * unit, x[2] * unit);
    let [bit, value, residue] = draws.map(|x| x[0]);
    println!("1. Picoseconds for one seed, median (least to greatest), on {seeds} seeds");
    println!("   a bit {}, or {:.1} GB of stream a second", show(draws[0], 1e12), 1e-9 / (8.0 * bit));
    println!("   a value modulo 16 {}, as long as {:.1} bits", show(draws[1], 1e12), value / bit);
    println!("   a residue {}, as long as {:.1} bits", show(draws[2], 1e12), residue / bit);
    println!(
        "2. Seconds for the blinds of 25 targets and Verdict: one slot; nine; added; added, at the rate of the count"
    );
    for (i, name) in ["GF(2^256)", "GR(16, 256)"].into_iter().enumerate() {
        let (nine, one) = (blinds[0][i], blinds[1][i]);
        let added = nine[0] - one[0];
        println!(
            "   {name}: {}; {}; {added:.2}; {:.1}",
            show(one, 1.0),
            show(nine, 1.0),
            added / (bit * RATE)
        );
    }
    println!("3. Seconds as timed; at the rate of the count");
    let draws = [
        ("the values of a core", 3.0 * value),
        ("those of an attempt, with no sum modulo q", 2.0 * value),
        ("the same with this sum at the time of a residue", 2.0 * value + residue),
    ];
    for (name, time) in draws {
        println!("   {name}: {:.2}; {:.2}", 1536.0 * seeds * time, 1536.0 * seeds * time / (bit * RATE));
    }
}
