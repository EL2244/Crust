//! The heap that a batch takes, in bytes that the allocator has handed out. A peak counts the bytes that a call reads
//! and the message that it forms. Seeds are fixed.
//!
//!     cargo run --release -p moulin-lines --example memory -- [KIND=T-of-N ...]
//!
//! - plain runs a sealed block on T parties in one process, at up to 0.6 GB for each: an honest one, and one in which
//!   a false bit forces a replay. packed does so on the most slots that the committee allows, with the least set for them.
//! - dealer takes the first party through round 2 of a sealed block on all N parties.
//! - plain-alone leads the first party by itself through an unsealed block on T parties, up to the last test of the
//!   check, on replies that have the due form and false values. It adds up the replies to all parties from their
//!   forms. packed-alone does so for the first party, which signs, and for the last, which helps.
//!
//! With no argument it runs plain=3-of-5, plain-alone=3-of-5 and dealer=3-of-32, in two minutes and 1.8 GB.
//! runs/memory.txt holds its reports.
#![allow(unsafe_code, clippy::result_large_err)]
#[path = "../support/run.rs"]
mod run;

use harness::Meter;
use harness::seed::{Seeds, fixed};
use moulin_core::pack::{Vector, len};
use moulin_lines::batch::{Lines, task};
use moulin_lines::hash::{BIND_BYTES, PIECE_BYTES, bind};
use moulin_lines::packed::{self, MOST_SLOTS, Packed};
use moulin_lines::sealed::Preparing;
use moulin_lines::suite::{Accepted, Of18, Of35, Suite};
use moulin_majority::channel::{Channel, Message};
use moulin_majority::committee::{Shared, Task};
use moulin_majority::coordinator::{Failure, Turn};
use moulin_majority::prepare::{Early, Outputs, Program};
use moulin_majority::sealed::{Prepare, Stop};
use moulin_majority::sign::Batch;
use moulin_majority::wire::{Cut, Field, Landed, Reply, Route, TAG};
use moulin_majority::{Abort, Step};
use run::Starts;
use run::majority::World;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};

thread_local! {
    /// The bytes of the account that the thread serves, and their peak.
    static HELD: Cell<(isize, isize)> = const { Cell::new((0, 0)) };
}

struct Count;

fn note(more: isize) {
    let _ = HELD.try_with(|held| held.set((held.get().0 + more, held.get().1.max(held.get().0 + more))));
}

// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        note(layout.size() as isize);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        note(-(layout.size() as isize));
        unsafe { System.dealloc(block, layout) }
    }

    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        note(size as isize - layout.size() as isize);
        unsafe { System.realloc(block, layout, size) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

/// The account of one machine: what it holds between calls, the peak of its last call, and its highest peak with the
/// round in which it came.
#[derive(Clone, Copy, Default)]
struct Heap {
    now: isize,
    last: isize,
    peak: (isize, usize),
}

impl Heap {
    /// Runs a call of this round, which reads so many bytes that came from others.
    fn on<T>(&mut self, round: usize, reads: usize, call: impl FnOnce() -> T) -> T {
        HELD.set((self.now, self.now));
        let out = call();
        let (now, peak) = HELD.get();
        (self.now, self.last) = (now, peak + reads as isize);
        self.peak = self.peak.max((self.last, round));
        out
    }

    /// The message leaves the machine.
    fn sends(&mut self, message: Vec<u8>) -> Option<Vec<u8>> {
        self.now -= message.capacity() as isize;
        Some(message)
    }
}

fn mb(bytes: isize) -> String {
    format!("{:.1} MB", bytes as f64 / 1e6)
}

/// The place that turns one bit of its message of round 5. It does so once, so the replay runs the honest program.
static LIAR: AtomicUsize = AtomicUsize::new(usize::MAX);

struct Liar<P>(P);

impl<P: Program> Program for Liar<P> {
    fn new(task: &Task) -> Self {
        Self(P::new(task))
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        let (mut out, order) = (self.0.step(e, landed)?, Ordering::SeqCst);
        if e.ch.round == 5 && LIAR.compare_exchange(e.ch.me, usize::MAX, order, order).is_ok() {
            out.as_mut().expect("a message").1[0][0] ^= 1;
        }
        Ok(out)
    }

    fn outputs(self) -> Outputs {
        self.0.outputs()
    }
}

impl<P: Program + Send> Starts for Liar<P> {}

struct Party<P> {
    prepare: Option<Prepare<P>>,
    batch: Option<Batch>,
    heap: Heap,
}

type Heard = Vec<Option<Vec<u8>>>;

/// One call at each party, on as many threads as the machine has.
fn each<P: Send>(
    parties: &mut [Party<P>],
    call: impl Fn(usize, &mut Party<P>) -> Option<Vec<u8>> + Sync,
) -> Heard {
    let (threads, call) = (std::thread::available_parallelism().map_or(1, usize::from), &call);
    let mut heard = Vec::new();
    for (c, some) in parties.chunks_mut(threads).enumerate() {
        std::thread::scope(|scope| {
            let mut jobs = Vec::new();
            for (i, party) in some.iter_mut().enumerate() {
                let job = move || call(threads * c + i, party);
                jobs.push(std::thread::Builder::new().stack_size(1 << 23).spawn_scoped(scope, job).unwrap());
            }
            heard.extend(jobs.into_iter().map(|job| job.join().unwrap()));
        });
    }
    heard
}

/// The party's answer to a reply.
fn answer<P: Program>(party: &mut Party<P>, round: usize, bytes: &[u8]) -> Option<Vec<u8>> {
    let prepare = party.prepare.as_mut().unwrap();
    match party.heap.on(round, bytes.len(), || prepare.round(bytes)).expect("the party answers") {
        Step::Send(message) => party.heap.sends(message),
        Step::Done(batch, message) => {
            party.batch = batch;
            party.heap.on(round, 0, || party.prepare = None);
            party.heap.sends(message)
        }
    }
}

fn keyed(t: usize, n: usize) -> (World, Shared) {
    let mut world = World::new(n, Seeds::Run(0));
    let committee = world.committee(t, 0, n);
    let shared = world.keygen(&mut Meter::new(n), &committee, 0).ok().unwrap();
    (world, shared)
}

/// A task on the least parties of a committee, with what a run needs beside it.
struct Run<'a> {
    world: &'a World,
    on: &'a Shared,
    suite: Suite,
    task: Task,
}

impl<'a> Run<'a> {
    fn plain(world: &'a World, on: &'a Shared, suite: Suite, size: usize) -> Self {
        let task = task(on, &Vec::from_iter(1..=size as u8), &suite).expect("the committee admits the set");
        Self { world, on, suite, task }
    }

    /// The most slots that the committee allows, with the least set for them.
    fn packed(world: &'a World, on: &'a Shared, suite: Suite) -> Self {
        let (t, f) = (on.committee.t(), on.committee.f());
        let k = (on.committee.n().div_ceil(2) - f).min(MOST_SLOTS);
        let set = Vec::from_iter(1..=t.max(2 * (f + k) - 1) as u8);
        Self { world, on, suite, task: packed::task(on, &set, &suite, k, t).expect("two slots or more") }
    }

    fn name(&self) -> String {
        let (committee, group) = (&self.on.committee, &self.task.group);
        let (directions, blocks) = (self.suite.profile.directions, group.k.max(1));
        let (t, n, size) = (committee.t(), committee.n(), group.size());
        format!("{directions} directions, {t} of {n}, {blocks} in a batch, {size} parties")
    }

    /// Round 1 of a sealed batch.
    fn start<P: Starts>(&self, desk: &mut Heap) -> (Preparing<P>, Vec<Party<P>>, Heard) {
        let (size, strings) = (self.task.group.size(), [0, 1].map(|k| fixed("memory strings", k)));
        let begin = || Preparing::start(self.on, self.task.clone(), &self.suite, strings, true);
        let (coordinator, bytes) = desk.on(0, 0, begin);
        let mut parties =
            Vec::from_iter((0..size).map(|_| Party { prepare: None, batch: None, heap: Heap::default() }));
        let messages = each(&mut parties, |i, party| {
            let (node, seed) = (&self.world.nodes[i], fixed("memory", i as u64));
            let (share, hedge) = (node.share.as_ref().unwrap(), node.hedge[..].try_into().ok());
            let begin = || P::start(share, &bytes, &self.suite, &seed, hedge, size);
            let (prepare, message) = party.heap.on(1, bytes.len(), begin).expect("the party starts");
            party.prepare = Some(prepare);
            party.heap.sends(message)
        });
        (coordinator, parties, messages)
    }

    /// A sealed batch among all parties of the set. If it is spoiled, the last party turns a bit.
    fn whole<P: Program + Send>(&self, spoiled: bool) {
        let (mut desk, mut sent, size) = (Heap::default(), 0, self.task.group.size());
        let (mut coordinator, mut parties, mut messages) = self.start::<Liar<P>>(&mut desk);
        LIAR.store(if spoiled { size - 1 } else { usize::MAX }, Ordering::SeqCst);
        for round in 1.. {
            let heard = std::mem::take(&mut messages);
            let reads = |messages: &Heard| messages.iter().flatten().map(Vec::len).sum();
            let turn = desk.on(round, reads(&heard), || coordinator.round(&heard));
            drop(heard);
            let (reply, done) = match turn {
                Ok(Turn::Reply(reply)) => (reply, false),
                Ok(Turn::Done(_, reply)) => (reply, true),
                Err(Stop::Failed(Failure::Disclose)) => {
                    let shown = each(&mut parties, |_, party| party.prepare.take()?.disclose());
                    let kept = desk.now;
                    let found = desk.on(round + 1, reads(&shown), || coordinator.identify(&shown));
                    assert!(
                        spoiled && found.cheaters == [size as u8],
                        "the replay names the party that lied"
                    );
                    let [sent, adds, kept] = [sent as isize, desk.last - kept, kept].map(mb);
                    println!(
                        "{}, one false bit: ends in round {round}, replies so far {sent}, the coordinator keeps {kept}, the replay adds {adds}",
                        self.name()
                    );
                    return;
                }
                Err(_) => panic!("a batch ends with its outputs or in a replay"),
            };
            // Helpers leave at the commit point.
            let readers = &mut parties[..coordinator.group().size()];
            sent += reply.common.len() + reply.private.iter().map(Vec::len).sum::<usize>();
            messages = each(readers, |i, party| answer(party, round + 1, &reply.to(i)));
            desk.on(round, 0, || drop(reply));
            if done {
                assert!(!spoiled && readers.iter().all(|party| party.batch.is_some()));
                break;
            }
        }
        let [first, last] = [parties[0].heap, parties[size - 1].heap];
        let most = parties.iter().map(|party| party.heap.peak.0).max().unwrap();
        println!(
            "{}, honest: peak of the first party {} (round {}), of the last {} (round {}), of any {}; the first keeps {}; peak of the coordinator {} (round {})",
            self.name(),
            mb(first.peak.0),
            first.peak.1,
            mb(last.peak.0),
            last.peak.1,
            mb(most),
            mb(first.now),
            mb(desk.peak.0),
            desk.peak.1,
        );
    }

    /// Round 2 of a sealed block at the first dealer.
    fn dealer<P: Starts>(&self) {
        let (mut coordinator, mut parties, messages) = self.start::<P>(&mut Heap::default());
        let Ok(Turn::Reply(reply)) = coordinator.round(&messages) else { panic!("round 1 passes") };
        let message = answer(&mut parties[0], 2, &reply.to(0)).unwrap();
        let [peak, message] = [parties[0].heap.last, message.len() as isize].map(mb);
        println!("{}, a dealer in round 2: peak {peak}, message {message}", self.name());
    }

    /// The party at this place alone in an unsealed batch, until its check fails on the false values.
    fn alone<P: Starts>(&self, place: usize) {
        let (mut heap, share) = (Heap::default(), self.world.nodes[place].share.as_ref().unwrap());
        let (bytes, seed, size) = (self.task.write(), fixed("memory", place as u64), self.task.group.size());
        let begin = || P::start(share, &bytes, &self.suite, &seed, None, size);
        let (mut party, first) = heap.on(1, bytes.len(), begin).expect("the party starts");
        let (mut message, mut replies, mut tags) = (heap.sends(first).unwrap(), 0, 0);
        let last = if self.task.group.k == 0 { 17 } else { 18 };
        for round in 2.. {
            let (reply, all, read) = forged(&party.early().ch, &message);
            match heap.on(round, reply.len(), || party.round(&reply)) {
                Ok(Step::Send(next)) => message = heap.sends(next).unwrap(),
                Err(Abort::FalseRelation | Abort::Inconsistent) if round == last => break,
                other => panic!("the party stops in round {round}, before its last test: {:?}", other.err()),
            }
            (replies, tags) = (replies + all, tags + read);
        }
        let ([peak, replies], round) = ([heap.peak.0, replies as isize].map(mb), heap.peak.1);
        println!(
            "{}, party {} alone: peak {peak} (round {round}), {tags} tags read, replies to all {replies}",
            self.name(),
            place + 1
        );
    }
}

/// Each value of this form is 1.
fn ones(form: &[Vector], out: &mut Vec<u8>) {
    form.iter().for_each(|vector| vector.write(out, std::iter::repeat_n(1, vector.count)));
}

/// The bytes that a field hands or gives to place j.
fn private(field: &Field, j: usize) -> usize {
    let piece = match field.route {
        Route::Echo => TAG,
        Route::Hand => len(&field.entry[0]),
        _ => 0,
    };
    len(&field.given[j]) + piece * field.sources(j).len()
}

/// A reply to a party's message that no other party has helped to form, the bytes of the replies to all places, and the
/// count of tags that the party reads. Listed points repeat the party's own, so that they fit each degree.
fn forged(ch: &Channel, message: &[u8]) -> (Vec<u8>, usize, usize) {
    let (fields, me) = (ch.fields(), ch.me);
    let own = Cut::message(fields, me, message).expect("the message has its form");
    let (mut common, mut mine, mut tags) = (Vec::new(), Vec::new(), 0);
    for (n, field) in fields.iter().enumerate() {
        let entry = |i: usize| {
            let (form, mut out) = (&field.entry[i], Vec::new());
            let points = form.iter().all(|vector| vector.modulus > 0) && *form == field.entry[me];
            if field.from.contains(&me) && (i == me || points) {
                return own.at(2 * n).to_vec();
            } else if *form == [Vector::bytes(BIND_BYTES)] {
                return bind(&ch.session, ch.group.number(i), &[1; PIECE_BYTES]);
            }
            ones(form, &mut out);
            out
        };
        match field.route {
            Route::List | Route::Echo => field.from.iter().for_each(|&i| common.extend(entry(i))),
            Route::Sum | Route::Word => ones(&field.entry[0], &mut common),
            _ => {}
        }
        ones(&field.given[me], &mut mine);
        for i in field.sources(me) {
            if field.route == Route::Echo {
                mine.extend(ch.tag(&field.name, i, me, &entry(i)));
                tags += 1;
            } else if field.route == Route::Hand {
                ones(&field.entry[0], &mut mine);
            }
        }
    }
    let to = |j: usize| fields.iter().map(|field| private(field, j)).sum::<usize>();
    assert_eq!(to(me), mine.len());
    let all = common.len() + (0..ch.group.size()).map(to).sum::<usize>();
    (Reply { common, private: vec![mine] }.to(0), all, tags)
}

fn measure<A: Accepted + Send>(kind: &str, world: &World, on: &Shared, set: usize) {
    let (plain, slots) = (|| Run::plain(world, on, A::SUITE, set), || Run::packed(world, on, A::SUITE));
    match kind {
        "plain" => [false, true].into_iter().for_each(|spoiled| plain().whole::<Lines<A>>(spoiled)),
        "packed" => [false, true].into_iter().for_each(|spoiled| slots().whole::<Packed<A>>(spoiled)),
        "dealer" => plain().dealer::<Lines<A>>(),
        "plain-alone" => plain().alone::<Lines<A>>(0),
        "packed-alone" => {
            let run = slots();
            [0, run.task.group.size() - 1].into_iter().for_each(|place| run.alone::<Packed<A>>(place));
        }
        _ => panic!("no such kind of run"),
    }
}

fn main() {
    let mut control = Heap::default();
    let kept = control.on(0, 7, || {
        let mut kept = vec![1u8; 1_000];
        drop(std::hint::black_box(vec![1u8; 4_000]));
        kept.reserve_exact(2_000);
        kept
    });
    assert_eq!(
        (control.now, control.last, kept.capacity()),
        (3_000, 5_007, 3_000),
        "the count sees known blocks"
    );
    let mut arguments = Vec::from_iter(std::env::args().skip(1));
    if arguments.is_empty() {
        arguments = Vec::from(["plain=3-of-5", "plain-alone=3-of-5", "dealer=3-of-32"].map(String::from));
    }
    for argument in &arguments {
        let (kind, sizes) = argument.split_once('=').expect("KIND=T-of-N");
        let (t, n) = sizes.split_once("-of-").expect("KIND=T-of-N");
        let [t, n]: [usize; 2] = [t, n].map(|text| text.parse().expect("a number"));
        let (world, on) = keyed(t, n);
        let set = if kind == "dealer" { n } else { t };
        measure::<Of35>(kind, &world, &on, set);
        measure::<Of18>(kind, &world, &on, set);
    }
}
