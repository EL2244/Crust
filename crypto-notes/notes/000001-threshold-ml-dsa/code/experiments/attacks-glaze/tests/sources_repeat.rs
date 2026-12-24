//! A source that repeats or is chosen, beside the number that a host joins to the 64 bytes at the start of the engine
//! (section 11 of specs/glaze.md). Seven cheaters play against one honest party at 8 of 8, on one approved message.
//! The key is dealt, blocks have their full size and coins are those of the engine. The engine is the one in the clear,
//! whose shown values no move reads; tests/sources_engine.rs plays a repeat on the lattice engine. The hosts are models.
use attacks_glaze::plain::World;
use attacks_glaze::report;
use attacks_glaze::sources::Desk;
use attacks_glaze::sources_uses::{Between, two_uses, yes};
use harness::seed::Seeds;
use moulin_mpc::engine::Plain;

const HIT: usize = 2;
const STUCK: [u8; 64] = [7; 64];

/// The bytes with their first eight changed as a number.
fn on_field(mut bytes: [u8; 64], f: impl Fn(u64) -> u64) -> [u8; 64] {
    let field = u64::from_le_bytes(bytes[..8].try_into().unwrap());
    bytes[..8].copy_from_slice(&f(field).to_le_bytes());
    bytes
}

/// How a host joins a number to the bytes of its source, or how a source answers the number that it expects.
type Join = fn([u8; 64], u64) -> [u8; 64];
const LEAVES: Join = |bytes, _| bytes;
const WRITES: Join = |bytes, n| on_field(bytes, |_| n);
const ADDS: Join = |bytes, n| on_field(bytes, |x| x.wrapping_add(n));
const SUBTRACTS: Join = |bytes, n| on_field(bytes, |x| x.wrapping_sub(n));
const XORS: Join = |bytes, n| on_field(bytes, |x| x ^ n);

/// The number at the start with this ordinal: the count, or a clock whose tick holds three starts. The coordinator can
/// send three tasks together, and finish the sessions in turn.
type Number = fn(u64) -> u64;
const COUNT: Number = |start| start;
const CLOCK: Number = |start| 1_000 + start / 3;

/// At the engine the source starts from a string that is filled with this byte. With later at 0 each later step
/// repeats bytes of its own.
fn play(
    byte: u8,
    host: Join,
    number: Number,
    source: Join,
    between: Between,
    later: fn(u64) -> u64,
) -> String {
    let w = World::dealt(8, Seeds::Fixed("attacks-glaze/sources"));
    let (desks, keys, mut starts) = ([Desk::new(&w, 3), Desk::new(&w, 1)], Vec::from_iter(&w.stores), 0);
    let mut made = |draw, other: bool| {
        let mut bytes = Vec::from_iter((0..8).map(|i| w.seeds.get("engine", i, draw)));
        bytes[HIT] = host(source([byte; 64], number(starts)), number(starts));
        starts += 1;
        let session = desks[usize::from(other)].session::<Plain>(&keys, &bytes).expect("a session");
        (session.id, session.coins)
    };
    two_uses(&w, HIT, 3, between, later, &mut made).verdict(&w, HIT)
}

fn key(releases: usize) -> String {
    format!("pools 2, ids 1, releases {releases}, share yes, forgery yes")
}

#[test]
fn a_source_that_repeats() {
    let stuck = |between, later| play(1, LEAVES, COUNT, LEAVES, between, later);
    report(
        "stuck source, the same pool again",
        &stuck(Between::Nothing, |_| 0),
        "pools 2, ids 1, releases 2, refused with Coordinator",
    );
    report("stuck source, one pool between", &stuck(Between::Pool, |_| 0), &key(4));
    report("stuck source, a new signer", &stuck(Between::Signer, |_| 0), &key(4));
    report(
        "stuck at the engine, new bytes at each later call",
        &stuck(Between::Pool, |run| run),
        "pools 4, ids 2, releases 7, no pair gives a share",
    );
}

#[test]
fn numbers_that_a_source_or_a_tick_cancels() {
    let with = |byte, host, number, source| play(byte, host, number, source, Between::Pool, |_| 0);
    report("added count, chosen source", &with(2, ADDS, COUNT, SUBTRACTS), &key(4));
    report("count by exclusive or, chosen source", &with(3, XORS, COUNT, XORS), &key(3));
    report("written clock, stuck source, three starts in a tick", &with(4, WRITES, CLOCK, LEAVES), &key(3));
}

/// A written count covers the field that a source can move, so one play serves for the three sources.
#[test]
fn a_written_count_holds() {
    let same = |n| [SUBTRACTS, XORS].iter().all(|source| WRITES(source(STUCK, n), n) == WRITES(STUCK, n));
    assert!((0..6).all(same));
    report(
        "written count, stuck or chosen source",
        &play(5, WRITES, COUNT, LEAVES, Between::Pool, |_| 0),
        "pools 4, ids 4, releases 10, no pair gives a share",
    );
}

/// A host with two processes, which keeps the count by all rules but one.
#[derive(Default)]
struct Host {
    dropped: &'static str,
    disk: [u64; 2],
    lasting: u64,
}

impl Host {
    fn keeps(&self, rule: &str) -> bool {
        self.dropped != rule
    }

    fn count(&mut self, process: usize) -> &mut u64 {
        &mut self.disk[if self.keeps("one count for all processes") { 0 } else { process }]
    }

    fn raise(&mut self, process: usize, to: u64) -> u64 {
        (*self.count(process), self.lasting) = (to, self.lasting.max(to));
        to
    }

    fn start(&mut self, process: usize) -> u64 {
        let next = *self.count(process) + 1;
        self.raise(process, next)
    }

    /// The disk goes back to this count. A host that keeps the rule takes the count from a place that outlasts it.
    fn back(&mut self, to: u64, rule: &str) {
        self.disk = [if self.keeps(rule) { self.lasting } else { to }; 2];
    }
}

/// A rule, and an event that gives the counts of two starts.
type Event = (&'static str, fn(&mut Host) -> [u64; 2]);

const EVENTS: [Event; 6] = [
    ("one count for all processes", |h| [h.start(0), h.start(1)]),
    ("one atomic act", |h| {
        if h.keeps("one atomic act") {
            return [h.start(0), h.start(1)];
        }
        let read = *h.count(0);
        [h.start(1), h.raise(0, read + 1)]
    }),
    ("raised before the start", |h| {
        let next = *h.count(0) + 1;
        // The process ends after its first message, so a later write is lost.
        [if h.keeps("raised before the start") { h.raise(0, next) } else { next }, h.start(0)]
    }),
    ("no restore sets it back", |h| {
        let (saved, first) = (*h.count(0), h.start(0));
        h.back(saved, "no restore sets it back");
        [first, h.start(0)]
    }),
    ("a drop keeps it", |h| {
        let first = h.start(0);
        h.back(0, "a drop keeps it");
        [first, h.start(0)]
    }),
    ("a new disk takes it over", |h| {
        let first = h.start(0);
        h.back(0, "a new disk takes it over");
        [first, h.start(0)]
    }),
];

/// The model says when a count comes twice, and the crate shows only that the nonce then repeats. The play on the clock
/// goes on from there. A restore, a drop and a new disk are one move in this model, and atomic starts do not
/// interleave.
#[test]
fn counts_that_come_twice() {
    let w = World::dealt(8, Seeds::Fixed("attacks-glaze/sources"));
    let desk = Desk::new(&w, 1);
    for (rule, event) in EVENTS {
        let repeats = |dropped| {
            let [a, b] = event(&mut Host { dropped, ..Host::default() });
            yes(desk.nonce(&w.stores[HIT], &WRITES(STUCK, a))
                == desk.nonce(&w.stores[HIT], &WRITES(STUCK, b)))
        };
        let outcome =
            format!("the nonce repeats without the rule {}, with it {}", repeats(rule), repeats(""));
        report(rule, &outcome, "the nonce repeats without the rule yes, with it no");
    }
}
