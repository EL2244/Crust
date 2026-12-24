//! Rows of Nunatak at 2 of 3 (one corrupt party): one attempt at a time and 4, 6 and 12 attempts in parallel, each
//! over batches of 16 attempts. In batches and signing E1 hosts the coordinator. The rows on parties count E1 with all
//! that it sends, receives and computes, and the coordinator's rows on these phases show E1 alone. Key generation has
//! a relay apart from the parties, on links that sign each reply of round 1 with ML-DSA-87.
//!
//! The first signature of a run starts on one batch. The stock in the setting is a floor: before each later message
//! the signers add batches until they hold at least so many attempts, which keeps the chance of a wait under 1% for
//! each such signature. A batch that a signature still waits for counts as online. The row store counts the key and
//! the names of the run's batches, and store-pool the most that ready attempts, nonces and their tags would take packed.
//!
//! Under the setting link = direct the dealer reaches E2 itself, computed from the same runs: coordinator-bytes-* are
//! E1's bytes without the parts that it relays, bytes-* those of the busiest party with E1 so counted, and
//! all-bytes-* the sum of the three.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench};
use nunatak::Roles;

const DESIGN: &str = "nunatak";
/// The design's pass rate.
const RATE: f64 = 0.152;

/// What a run leaves beside its meter: World::relayed, the bytes of key and names, those of the pool, and the number
/// of signatures.
struct Counts {
    relayed: [u64; 2],
    store: usize,
    pool: usize,
    signatures: u64,
}

/// The fewest attempts, in whole sets, that all fail with a chance under 1%.
fn stock(width: usize) -> usize {
    (1..).map(|sets| sets * width).find(|&s| (1.0 - RATE).powi(s as i32) < 0.01).expect("a stock")
}

/// Signs count messages from a fresh key on the seeds of one repeat.
fn run(repeat: u64, width: usize, batch: usize, count: u64) -> (Meter, Counts) {
    let roles = Roles::new(2, 0, 1).expect("roles");
    let mut meter = Meter::new(3);
    let mut world = World::generate_signed(&mut meter, Seeds::Run(repeat)).expect("a key");
    let mut meter = meter.hosted_by(roles.first);
    let (key, mut pool) = (world.parties[roles.first].store(), 0);
    for i in 0..count {
        while world.parties[roles.first].ready(roles) < if i == 0 { width } else { stock(width) } {
            world.batch(&mut meter, roles, batch).expect("a batch");
        }
        let held = world.parties[roles.first].store().max(world.parties[roles.second].store());
        pool = pool.max(held - key - 64 * world.counter as usize);
        let message = format!("message {i}");
        world.sign(&mut meter, roles, b"", message.as_bytes(), width, batch).expect("a signature");
    }
    let store = key + 64 * world.counter as usize;
    (meter, Counts { relayed: world.relayed, store, pool, signatures: count })
}

/// The rows on bytes with a direct link from the dealer to E2.
fn direct(setting: &Setting, meters: &[Meter], counts: &[Counts]) {
    for (name, offline, online) in [("later", 1, 1), ("online", 0, 1), ("offline", 1, 0)] {
        // The bytes that E1 (party 0), E2 and the dealer send in these phases.
        let sent = |m: &Meter, c: &Counts| {
            let (a, b) = (m.of(Phase::Offline), m.of(Phase::Online));
            let first = offline * (a.sent[0] - c.relayed[0]) + online * (b.sent[0] - c.relayed[1]);
            [first, offline * a.sent[1] + online * b.sent[1], offline * a.sent[2] + online * b.sent[2]]
        };
        let row = |what: &str, of: fn([u64; 3]) -> u64| {
            let each = meters.iter().zip(counts).map(|(m, c)| (of(sent(m, c)) as f64, c.signatures));
            Row::mean(DESIGN, setting, &format!("{what}-{name}"), "B", &each.collect::<Vec<_>>()).print();
        };
        row("bytes", |s| s[0].max(s[1]).max(s[2]));
        row("coordinator-bytes", |s| s[0]);
        row("all-bytes", |s| s[0] + s[1] + s[2]);
    }
}

fn main() {
    let quick = bench::quick();
    let (repeats, count) = if quick { (1, 3) } else { (4, 150) };
    let widths: &[usize] = if quick { &[1] } else { &[1, 4, 6, 12] };
    for &width in widths {
        let batch = 16;
        let setting = Setting::new(2, 3, 1)
            .with("batch", batch)
            .with("parallel", width)
            .with("stock", stock(width))
            .with_text("coordinator", "signer");
        let (meters, counts): (Vec<Meter>, Vec<Counts>) =
            (0..repeats).map(|r| run(r, width, batch, count)).unzip();
        bench::rows(DESIGN, &setting, &meters).iter().filter(|row| row.what != "store").for_each(Row::print);
        let each = |of: fn(&Counts) -> usize| counts.iter().map(|c| (of(c) as f64, 1)).collect::<Vec<_>>();
        Row::mean(DESIGN, &setting, "store", "B", &each(|c| c.store)).print();
        Row::mean(DESIGN, &setting, "store-pool", "B", &each(|c| c.pool)).print();
        direct(&setting.with_text("link", "direct"), &meters, &counts);
    }
    let setting = Setting::new(2, 3, 1);
    let mut world = World::import(Seeds::Run(99));
    let mut meter = Meter::new(3);
    let roles = Roles::new(2, 0, 1).expect("roles");
    let sig = world.sign(&mut meter, roles, b"", b"verify", 1, 16).expect("a signature");
    Row::exact(DESIGN, &setting, "verify-bytes", sig.len(), "B").print();
    Row::time(DESIGN, &setting, "verify-time", || {
        mldsa::verify(mldsa::Set::MlDsa65, &world.pk, b"", b"verify", &sig)
    })
    .print();
}
