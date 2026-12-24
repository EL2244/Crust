//! Counts of long runs on batches of 32 attempts: the bytes of each batch by its plan, the items and bytes of signing,
//! and the ends of z beside those of the stock signer. calc/variants/nunatak_counts.py and nunatak_ends.py read the report.
//!
//! For one and for six attempts at once, eight keys sign 500 messages each. Before each message the signers add batches
//! until they hold the stock of benches/rows.rs. The batch before the first message is left out and those after the last
//! are counted, so a run ends with more attempts and nonces than it starts with. The bytes that E1 relays stand apart.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use harness::Meter;
use harness::seed::Seeds;
use mldsa::Set;
use nunatak::party::Signed;
use nunatak::{Abort, Roles};
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const BATCH: usize = 32;
const KEYS: u64 = 8;
const MESSAGES: usize = 500;
const STOCK_MESSAGES: usize = 5000;
/// The size above which the largest coefficient of z is counted.
const END: i64 = 523_564;
const ITEMS: [&str; 7] = ["start", "open", "close", "answer", "release", "reject", "skip"];

/// The least and the largest coefficient of z, and the signatures with one above END in size.
#[derive(Clone, Copy, Default)]
struct Ends {
    signatures: usize,
    above: usize,
    least: i64,
    most: i64,
}

impl Ends {
    fn add(&mut self, sig: &[u8]) {
        let mut size = 0;
        for i in 0..1280 {
            let at = 48 + 20 * i / 8;
            let word = u32::from_le_bytes([sig[at], sig[at + 1], sig[at + 2], 0]) >> (20 * i % 8);
            let z = (1 << 19) - (word & 0xfffff) as i64;
            (self.least, self.most, size) = (self.least.min(z), self.most.max(z), size.max(z.abs()));
        }
        self.signatures += 1;
        self.above += (size > END) as usize;
    }

    fn join(&mut self, other: Ends) {
        self.signatures += other.signatures;
        self.above += other.above;
        (self.least, self.most) = (self.least.min(other.least), self.most.max(other.most));
    }
}

#[derive(Default)]
struct Counts {
    /// For fresh and old nonces, and the bytes of the dealer, E1, E2 and the relay with the round trips: batches.
    batches: BTreeMap<[usize; 7], usize>,
    /// For a kind of item and its bytes, with its head: items.
    items: BTreeMap<[usize; 2], usize>,
    /// Frames and bytes of E1 and of E2 in signing.
    frames: [[usize; 2]; 2],
    waits: usize,
    ends: Ends,
}

impl Counts {
    fn frame(&mut self, signer: usize, frame: &[u8]) {
        let number = |at: usize| u32::from_le_bytes(frame[at..at + 4].try_into().unwrap()) as usize;
        let mut at = 5;
        for _ in 0..number(1) {
            let kind = frame[at] as usize;
            let name = if kind == 0 { 68 } else { 4 };
            let bytes = 1 + name + 4 + number(at + 1 + name);
            *self.items.entry([kind, bytes]).or_default() += 1;
            at += bytes;
        }
        assert_eq!(at, frame.len());
        self.frames[signer][0] += 1;
        self.frames[signer][1] += frame.len();
    }

    fn join(&mut self, other: Counts) {
        for (plan, count) in other.batches {
            *self.batches.entry(plan).or_default() += count;
        }
        for (item, count) in other.items {
            *self.items.entry(item).or_default() += count;
        }
        for i in 0..4 {
            self.frames[i / 2][i % 2] += other.frames[i / 2][i % 2];
        }
        self.waits += other.waits;
        self.ends.join(other.ends);
    }
}

fn batch(world: &mut World, roles: Roles, counts: &mut Counts) -> Result<(), Abort> {
    let (e1, e2, d) = (roles.first, roles.second, roles.dealer);
    world.counter += 1;
    let (seeds, clock, parties) = (world.seeds, world.counter, &mut world.parties);
    let plan = parties[e1].plan(roles, BATCH);
    let (fresh, old) = (plan.fresh, plan.old.len());
    let begun = parties[e1].begin(plan, &seeds.get("n1", e1, clock), clock)?;
    let joined = parties[e2].join(roles, &begun, &seeds.get("n2", e2, clock), clock)?;
    let request = parties[e1].ask(&joined)?;
    let dealt = parties[d].deal(roles, &request)?;
    let mut message = parties[e1].dealt(&dealt)?;
    let relayed = 4 + u32::from_le_bytes(message[..4].try_into().unwrap()) as usize;
    let (mut first, mut second, mut rounds) = (begun.len() + request.len(), joined.len(), 2);
    loop {
        first += message.len();
        let Some(reply) = parties[e2].exchange(&message)? else { break };
        second += reply.len();
        rounds += 1;
        message = parties[e1].exchange(&reply)?.ok_or(Abort::Order)?;
    }
    let key = [fresh, old, dealt.len(), first - relayed, second, relayed, rounds];
    *counts.batches.entry(key).or_default() += 1;
    Ok(())
}

fn sign(world: &mut World, roles: Roles, m: &[u8], width: usize, counts: &mut Counts) -> Result<(), Abort> {
    let (e1, e2) = (roles.first, roles.second);
    let mut approval = world.parties[e2].approve(roles, b"", m)?;
    loop {
        let mut out = world.parties[e1].sign(roles, b"", m, width);
        while let Ok(frame) = &out {
            counts.frame(0, frame);
            let reply = world.parties[e2].cosign(&mut approval, frame)?;
            counts.frame(1, &reply);
            out = match world.parties[e1].signing(&reply) {
                Ok(Signed::Send(next)) => Ok(next),
                Ok(Signed::Signature(sig)) => {
                    harness::stock::assert_verifies(&world.pk, b"", m, &sig);
                    counts.ends.add(&sig);
                    return Ok(());
                }
                Err(e) => Err(e),
            };
        }
        assert!(matches!(out, Err(Abort::Used)));
        counts.waits += 1;
        batch(world, roles, counts)?;
    }
}

fn run(key: u64, width: usize, stock: usize) -> Result<Counts, Abort> {
    let roles = Roles::new(2, 0, 1).expect("roles");
    let mut world = World::generate(&mut Meter::new(3), Seeds::Run(1000 * width as u64 + key))?;
    let mut counts = Counts::default();
    batch(&mut world, roles, &mut Counts::default())?;
    for i in 0..MESSAGES {
        sign(&mut world, roles, format!("message {i}").as_bytes(), width, &mut counts)?;
        while world.parties[roles.first].ready(roles) < stock {
            batch(&mut world, roles, &mut counts)?;
        }
    }
    Ok(counts)
}

fn stock_signer() -> Ends {
    let (mut pk, mut sk, mut sig, mut ends) = (vec![0; 1952], vec![0; 4032], vec![0; 3309], Ends::default());
    for key in 0..KEYS {
        assert!(mldsa::sign::keygen(Set::MlDsa65, &Seeds::Run(key).get("stock", 0, 0), &mut pk, &mut sk));
        for i in 0..STOCK_MESSAGES {
            let m = format!("message {i}");
            assert!(mldsa::sign::sign(Set::MlDsa65, &sk, b"", m.as_bytes(), &[0; 32], &mut sig));
            ends.add(&sig);
        }
    }
    ends
}

fn main() {
    let settings = [(1, 28), (6, 30)];
    let all = [Mutex::new(Counts::default()), Mutex::new(Counts::default())];
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get()) {
            scope.spawn(|| {
                loop {
                    let job = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&(width, stock)) = settings.get(job / KEYS as usize) else { break };
                    let counts = run(job as u64 % KEYS, width, stock).expect("an honest run");
                    all[job / KEYS as usize].lock().unwrap().join(counts);
                }
            });
        }
    });
    let show = |e: Ends| {
        format!("above {END} in {} of {}, least {}, most {}", e.above, e.signatures, e.least, e.most)
    };
    for ((width, stock), counts) in settings.into_iter().zip(all) {
        let c = counts.into_inner().unwrap();
        println!(
            "at once {width}, stock {stock}, attempts in a batch {BATCH}, waits for a batch {}",
            c.waits
        );
        println!("  batches: fresh, old, bytes of dealer, E1, E2 and relay, round trips, times");
        for (plan, times) in &c.batches {
            println!("  plan {} {times}", plan.map(|x| x.to_string()).join(" "));
        }
        println!("  items of signing: kind, bytes with the head, times");
        for ([kind, bytes], times) in c.items {
            println!("  item {} {bytes} {times}", ITEMS[kind]);
        }
        println!(
            "  frames and bytes E1 {} {} E2 {} {}",
            c.frames[0][0], c.frames[0][1], c.frames[1][0], c.frames[1][1]
        );
        println!("  z {}", show(c.ends));
    }
    println!("stock signer, z {}", show(stock_signer()));
}
