//! Pass rates, bytes and rounds of signing on fixed seeds, for section 6 of proofs/stateless-four.md and for
//! calc/variants/four_schedule_costs.py, which reads both reports in runs/.
//!
//! Usage: cargo run --release -p nunatak-stateless --example costs -- rates|schedules [quick]
//!
//! rates signs 1,000 messages in the clear on each of 48 dealt and 16 generated keys, and counts how the attempts up
//! to the one that signs end. schedules signs 40 messages on each of 13 dealt keys, on seeds that the benchmark does
//! not use, under the five schedules of Table 1 with honest parties 0, 1 and 2 as D, E1 and E2. It prints the
//! verdicts and the costs of each message, and then signs the first schedule again with parties that keep no session.
//! A verdict is a letter: w fails (T1), h fails (T2), F passes both and fails (T3), S passes all three. The stock
//! verifiers accept each signature, and refuse it on another message.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Schedule, World, four_triples};
use harness::seed::Seeds;
use harness::{Meter, Phase, stock};
use mldsa::ring::{add, mul, reduce, sub};
use nunatak_stateless::keys::{Keys, PIECE_LEN};
use nunatak_stateless::link::formatted;
use nunatak_stateless::params::{COMMIT_LEN, NONCE_LEN};
use nunatak_stateless::pieces::{Masks, Nonce, commit_piece, index, shift};
use nunatak_stateless::reference::sign_in_clear;
use nunatak_stateless::sign::{self, Low};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Mutex;

/// Nonces live at once, spare nonces and attempts a nonce.
const ROWS: [(usize, usize, usize); 5] = [(1, 0, 2), (1, 1, 4), (2, 0, 4), (2, 0, 8), (4, 0, 12)];

/// The verdicts on nonce nu, up to its first attempt that passes (T1) and (T2).
fn verdicts(keys: &[Keys; 4], mu: &[u8; 64], nu: u32) -> String {
    let (key, holder) = (&keys[0], |j: usize| &keys[(j + 1) % 4]);
    let s: Vec<u32> =
        (0..PIECE_LEN).map(|i| (0..4).fold(0, |sum, j| add(sum, holder(j).pieces[j][i]))).collect();
    let pieces = [0, 1, 2, 3].map(|j| Nonce::expand(&holder(j).seeds[j], &key.kd, mu, nu));
    let top =
        |x: &mut dyn Iterator<Item = u64>, b, constant| x.fold(constant, |sum, x| sum + index(x, b)) >> b;
    let g: Vec<u8> =
        (0..NONCE_LEN).map(|i| (top(&mut pieces.iter().map(|p| p.x(i)), 17, 1) & 7) as u8).collect();
    let mut out = String::new();
    for a in 0.. {
        let mut x = vec![shift(&key.public.a, &g)];
        for j in 0..4 {
            let masks = Masks::expand(&holder(j).seeds[j], &key.kd, mu, nu, a);
            x.push(commit_piece(&key.public.a, &pieces[j], &masks));
        }
        let w1: Vec<u8> =
            (0..COMMIT_LEN).map(|i| (top(&mut x.iter().map(|x| x[i]), 15, 2) & 15) as u8).collect();
        let (_, c) = sign::challenge(mu, &w1);
        let (cs1, cs2) = sign::times_c(&c, &s);
        let low: Vec<u32> =
            (0..COMMIT_LEN).map(|i| sub(reduce(x.iter().map(|x| x[i]).sum()), mul(16, cs2[i]))).collect();
        match sign::low_test(&low, &w1, &sign::ct0(&c, &key.t0)) {
            Low::Window(_) => out.push('w'),
            Low::Hints => out.push('h'),
            Low::Pass => {
                let high: Vec<u32> = (0..NONCE_LEN)
                    .map(|i| add(reduce(pieces.iter().map(|p| p.x(i)).sum()), mul(8, cs1[i])))
                    .collect();
                out.push(if sign::high_test(&high).is_some() { 'F' } else { 'S' });
                break;
            }
        }
    }
    out
}

/// The signature of a message by the crate's definition, and the verdicts on each nonce up to the one that signs and
/// on some more. It stops if the verdicts name another attempt than the definition.
fn in_clear(world: &World, keys: &[Keys; 4], message: &[u8], more: u32) -> (Vec<u8>, Vec<String>) {
    let m = formatted(b"", message).expect("a short context");
    let (sig, nu, a) = sign_in_clear(keys, &m).expect("a signature");
    let mu = sign::mu(&keys[0].tr(), &m);
    let table: Vec<String> = (0..=nu + more).map(|n| verdicts(keys, &mu, n)).collect();
    assert_eq!(table.iter().position(|v| v.ends_with('S')), Some(nu as usize));
    assert_eq!(table[nu as usize].len(), a as usize + 1);
    stock::assert_verifies(&world.pk, b"", message, &sig);
    stock::assert_refused(&world.pk, b"", b"another message", &sig);
    (sig, table)
}

fn decoded(world: &World) -> Box<[Keys; 4]> {
    Box::new([0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).expect("stored keys")))
}

/// The results of a job for each seed, in the order of the seeds.
fn each<T: Send>(seeds: std::ops::Range<u64>, job: impl Fn(u64) -> T + Sync) -> Vec<T> {
    let (todo, done) = (Mutex::new(seeds), Mutex::new(Vec::new()));
    let work = || {
        loop {
            let next = todo.lock().unwrap().next();
            let Some(seed) = next else { break };
            let result = job(seed);
            done.lock().unwrap().push((seed, result));
        }
    };
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get()) {
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, work).expect("a thread");
        }
    });
    let mut done = done.into_inner().unwrap();
    done.sort_by_key(|x| x.0);
    done.into_iter().map(|x| x.1).collect()
}

/// A share with its standard error.
fn share(part: usize, of: usize) -> String {
    let p = part as f64 / of as f64;
    format!("{p:.4} +- {:.4} ({part} of {of})", (p * (1.0 - p) / of as f64).sqrt())
}

fn rates(quick: bool) {
    let (dealt, generated, count) = if quick { (1, 1, 5) } else { (48, 16, 1000) };
    println!("keys, seed: w h F S; nonces, of which the first attempt passed (T1) and (T2)");
    for (name, seeds) in [("dealt", 100..100 + dealt), ("generated", 200..200 + generated)] {
        let counts = each(seeds.clone(), |seed| {
            let world = match name {
                "dealt" => World::generate(Seeds::Run(seed)),
                _ => World::keygen(&mut Meter::new(4), Seeds::Run(seed)),
            };
            let (keys, mut n) = (decoded(&world), [0; 6]);
            for i in 0..count {
                for nonce in in_clear(&world, &keys, format!("message {i}").as_bytes(), 0).1 {
                    nonce.chars().for_each(|v| n["whFS".find(v).unwrap()] += 1);
                    (n[4], n[5]) = (n[4] + 1, n[5] + (nonce.len() == 1) as usize);
                }
            }
            n
        });
        for (seed, n) in seeds.zip(&counts) {
            println!("{name} {seed}: {} {} {} {}; {} {}", n[0], n[1], n[2], n[3], n[4], n[5]);
        }
        let [w, h, f, s, nonces, first] =
            [0, 1, 2, 3, 4, 5].map(|k| counts.iter().map(|n| n[k]).sum::<usize>());
        println!("{name} keys, {s} signatures");
        println!("  (T1): {}", share(h + f + s, w + h + f + s));
        println!("  (T2) after (T1): {}", share(f + s, h + f + s));
        println!("  (T1) and (T2): {}", share(f + s, w + h + f + s));
        println!("    first attempts: {}", share(first, nonces));
        println!("    later attempts: {}", share(nonces - first, w + h + f + s - nonces));
        println!("  (T3): {}", share(s, f + s));
        println!("  all three: {}", share(s, w + h + f + s));
    }
}

/// Rounds, bytes sent and bytes received by D, E1 and E2 for each message. With no cache a party refuses each request
/// that names its session, so only requests that start or replay a session count as received.
fn costs(seed: u64, row: usize, cache: bool, wanted: &[Vec<u8>]) -> Vec<[u64; 7]> {
    let (nonces, spare, attempts) = ROWS[row];
    let (mut world, mut meter) = (World::generate(Seeds::Run(seed)), Meter::new(4));
    world.lose_caches = !cache;
    let received = Rc::new(RefCell::new([0; 4]));
    let seen = received.clone();
    meter.tamper(move |hop, m| {
        if !hop.from_party && (cache || m[32] != 1) {
            seen.borrow_mut()[hop.party] += m.len() as u64;
        }
        Some(m)
    });
    let (mut out, mut before) = (Vec::new(), [0; 7]);
    for (i, want) in wanted.iter().enumerate() {
        let schedule = Schedule { plan: 1, nonces, spare, attempts };
        let message = format!("message {i}");
        let (sig, counts) =
            world.sign(&mut meter, b"", message.as_bytes(), schedule, &four_triples()).expect("a signature");
        assert!(sig == *want && counts.failed_triples == 0);
        let (t, r) = (meter.of(Phase::Online), received.borrow());
        assert_eq!(t.sent[3] + r[3], 0);
        let now = [t.rounds, t.sent[0], t.sent[1], t.sent[2], r[0], r[1], r[2]];
        out.push(std::array::from_fn(|k| now[k] - before[k]));
        before = now;
    }
    out
}

/// A mean with its standard error.
fn mean(values: impl Iterator<Item = f64>) -> String {
    let v: Vec<f64> = values.collect();
    let (n, m) = (v.len() as f64, v.iter().sum::<f64>() / v.len() as f64);
    format!("{m:.1} +- {:.1}", (v.iter().map(|x| (x - m) * (x - m)).sum::<f64>() / (n - 1.0) / n).sqrt())
}

fn schedules(quick: bool) {
    let (seeds, count) = if quick { (4..5, 2) } else { (4..17, 40) };
    let tables = each(seeds.clone(), |seed| {
        let world = World::generate(Seeds::Run(seed));
        let keys = decoded(&world);
        let one = |i| in_clear(&world, &keys, format!("message {i}").as_bytes(), 3);
        (0..count).map(one).unzip::<_, _, Vec<_>, Vec<_>>()
    });
    // Job 6 k + r is row r on key k, and r = 5 is the first row with no cache.
    let runs = each(0..6 * tables.len() as u64, |job| {
        let (key, row) = (job as usize / 6, job as usize % 6);
        costs(seeds.start + key as u64, row % 5, row < 5, &tables[key].0)
    });
    println!(
        "seed, message: verdicts on nonces 0, 1, ...; for each schedule rounds and bytes sent by D, E1, E2"
    );
    for (key, (_, table)) in tables.iter().enumerate() {
        for (i, verdicts) in table.iter().enumerate() {
            let cost =
                |r: usize| runs[6 * key + r][i][..4].iter().map(u64::to_string).collect::<Vec<_>>().join(" ");
            let rows: Vec<String> = (0..5).map(cost).collect();
            println!("{} {i}: {}; {}", seeds.start + key as u64, verdicts.join(" "), rows.join("; "));
        }
    }
    let signed = |v: &Vec<String>| v.iter().position(|v| v.ends_with('S')).unwrap();
    let all = || tables.iter().flat_map(|t| &t.1);
    let tested = all().map(|v| v[..=signed(v)].concat().len()).sum();
    println!("attempts that pass all three tests: {}", share(all().count(), tested));
    for r in 0..6 {
        let all = || runs.iter().skip(r).step_by(6).flatten();
        let kb = |k: usize| mean(all().map(|x| x[k] as f64 / 1e3));
        let mut rounds: Vec<u64> = all().map(|x| x[0]).collect();
        rounds.sort();
        let (nonces, spare, attempts) = ROWS[r % 5];
        println!(
            "nonces {nonces}, spare {spare}, attempts {attempts}{}",
            if r < 5 { "" } else { ", no cache" }
        );
        if r < 5 {
            let p95 = rounds[(rounds.len() * 95).div_ceil(100) - 1];
            println!("  rounds {}, at 95% {p95}", mean(all().map(|x| x[0] as f64)));
            let four = mean(all().map(|x| (x[1] + x[2] + x[3]) as f64 / 4e3));
            println!("  kB sent by D {}, E1 {}, E2 {}; mean of four {four}", kb(1), kb(2), kb(3));
        }
        println!("  kB received by D {}, E1 {}, E2 {}", kb(4), kb(5), kb(6));
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let quick = args.get(1).is_some_and(|a| a == "quick");
    match args.first().map(String::as_str) {
        Some("rates") => rates(quick),
        Some("schedules") => schedules(quick),
        _ => eprintln!("use: costs rates|schedules [quick]"),
    }
}
