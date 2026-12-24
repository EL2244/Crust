//! The old bytes of the stack that the empty places of a state take along, and an echo that does not leave.
#![allow(unsafe_code, clippy::result_large_err)]
#[path = "../support/run.rs"]
mod run;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::hint::black_box;

use harness::Meter;
use harness::seed::Seeds;
use moulin_helped::committee::batch;
use moulin_helped::coordinator::{self, FourRounds, long, long_key_file};
use moulin_helped::deposit::{Long, Ready, SHORT};
use moulin_helped::keygen;
use moulin_helped::sealed::{Desk, KeyGen, Keying, Prepare, Reshare};
use moulin_helped::short::Short;
use moulin_majority::Step;
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::coordinator::{Online, Turn};
use moulin_majority::sealed::Source;
use run::{World, framed};

const PAINT: u8 = 0xa5;
/// Padding, or one unused word.
const MOST: usize = 8;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    /// The longest run of paint so far, and the size of the value or block that held it.
    static LONGEST: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    /// The first halves of the last blocks of two tags that went, and the count of all.
    static HALVES: RefCell<([[u8; 32]; 256], usize)> = const { RefCell::new(([[0; 32]; 256], 0)) };
}

fn search(at: *const u8, size: usize) {
    let (mut run, mut longest) = (0, 0);
    for i in 0..size {
        // SAFETY: the callers give the start and the size of a live value or block.
        run = if unsafe { at.add(i).read_volatile() } == PAINT { run + 1 } else { 0 };
        longest = longest.max(run);
    }
    LONGEST.set(LONGEST.get().max((longest, size)));
}

/// The allocator. A block starts as zeros, one that grows always moves, and small ones are searched when they go.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() <= 1 << 16 && ON.try_with(Cell::get) == Ok(true) {
            search(block, layout.size());
            if layout.size() == 64 {
                // SAFETY: the block is live and has 64 bytes.
                let half = unsafe { block.cast::<[u8; 32]>().read_volatile() };
                HALVES.with_borrow_mut(|(kept, n)| (kept[*n % 256], *n) = (half, *n + 1));
            }
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// Runs a call on a painted stack.
fn painted<T>(call: impl FnOnce() -> T) -> T {
    #[inline(never)]
    fn paint() {
        black_box(&mut [PAINT; 1 << 18]);
    }
    #[inline(never)]
    fn below<T>(call: impl FnOnce() -> T) -> T {
        call()
    }
    paint();
    ON.set(true);
    let out = below(call);
    ON.set(false);
    out
}

/// The same on a state, whose own bytes are searched after the call.
fn step<S, T>(state: &mut S, call: impl FnOnce(&mut S) -> T) -> T {
    let out = painted(|| call(state));
    search((state as *const S).cast(), size_of::<S>());
    out
}

/// A state after its start, in a block of its own, and what it sends first.
fn started<S>(start: impl FnOnce() -> (S, Vec<u8>)) -> (Box<S>, Vec<u8>) {
    let apart = |(state, message)| (Box::new(state), message);
    let (mut state, message): (Box<S>, _) = painted(|| apart(start()));
    step(&mut *state, |_| ());
    (state, message)
}

/// The parties of a session, where one that has left is None.
struct Parties<S>(Vec<Option<Box<S>>>);

/// Parties after their start, with their first messages.
type Begun<S> = (Parties<S>, Vec<Option<Vec<u8>>>);

impl<S> Parties<S> {
    /// Starts the parties at these of n places, and gives the first messages.
    fn start(n: usize, places: &[usize], mut start: impl FnMut(usize) -> (S, Vec<u8>)) -> Begun<S> {
        let one = |p| places.contains(&p).then(|| started(|| start(p))).unzip();
        let (parties, messages) = (0..n).map(one).unzip();
        (Self(parties), messages)
    }

    /// One round. It gives the messages, and keeps what the parties end with.
    fn round<T>(
        &mut self,
        kept: &mut Vec<T>,
        mut round: impl FnMut(usize, &mut S) -> Step<Option<T>>,
    ) -> Vec<Option<Vec<u8>>> {
        let answer = |(p, place): (usize, &mut Option<Box<S>>)| match step(&mut **place.as_mut()?, |party| {
            round(p, party)
        }) {
            Step::Send(message) => Some(message),
            Step::Done(result, message) => {
                kept.extend(result);
                painted(|| *place = None);
                Some(message)
            }
        };
        self.0.iter_mut().enumerate().map(answer).collect()
    }
}

fn some<T>(step: Step<T>) -> Step<Option<T>> {
    match step {
        Step::Send(message) => Step::Send(message),
        Step::Done(result, message) => Step::Done(Some(result), message),
    }
}

fn few(what: &str) {
    let (longest, size) = LONGEST.take();
    assert!(longest <= MOST, "{what}: {longest} old bytes in a value or block of {size}");
}

/// A run that makes or moves a key.
fn key_run<S>(
    mut desk: Box<Keying>,
    n: usize,
    start: impl FnMut(usize) -> (S, Vec<u8>),
    round: impl Fn(&mut S, &[u8]) -> Step<Option<Share>>,
) -> (Shared, Vec<Share>) {
    let ((mut parties, mut messages), mut shares) =
        (Parties::start(n, &Vec::from_iter(0..n), start), Vec::new());
    loop {
        match step(&mut *desk, |desk| desk.round(&messages)).unwrap() {
            Turn::Reply(reply) => messages = parties.round(&mut shares, |p, x| round(x, &reply.to(p))),
            Turn::Done(on, _) => {
                painted(|| drop(desk));
                return (on, shares);
            }
        }
    }
}

#[test]
fn the_search_sees_an_empty_place() {
    let empty = || {
        let mut place: Option<[u8; 256]> = None;
        black_box(&mut place);
        black_box(Box::new(place))
    };
    step(&mut *painted(empty), |_| ());
    assert!(LONGEST.take().0 >= 128, "in a state");
    painted(|| drop(empty()));
    assert!(LONGEST.take().0 >= 128, "in a block that goes");
}

#[test]
fn a_state_takes_few_old_bytes_of_the_stack_along() {
    let world = World::new(6, Seeds::Fixed("wipe"));
    let (old, new) = (world.committee(2, 1, 0, 3), world.committee(2, 1, 3, 3));
    let kem = |i: usize| -> &[u8; 64] { world.nodes[i].kem[..].try_into().unwrap() };
    let source = |i, run| Source::new(&world.seeds.get("wipe", i, run), &[i as u8; 64], 0);
    let (desk, task) = started(|| Keying::keygen(&old, true).unwrap());
    let make = |i| KeyGen::start(&old, kem(i), &task, &source(i, 0)).unwrap();
    let (on, shares) = key_run(desk, 3, make, |party, reply| some(party.round(reply).unwrap()));
    few("key generation");
    let (desk, task) = started(|| Keying::reshare(&on, &[1, 2], &new, true).unwrap());
    let start = |p: usize| match p < 2 {
        true => Reshare::give(&shares[p], &new, kem(p), &task, &source(p, 1)).unwrap(),
        false => Reshare::take(&on, &new, kem(p + 1), &task, &source(p, 1)).unwrap(),
    };
    assert_eq!(key_run(desk, 5, start, |party, reply| party.round(reply).unwrap()).1.len(), 3);
    few("a resharing");
    painted(|| drop(black_box(Box::new(coordinator::Keying::keygen(&old).unwrap().0))));
    painted(|| drop(black_box(Box::new(coordinator::Keying::reshare(&on, &[1, 2], &new).unwrap().0))));
    few("the coordinator with the layer off");
    signing(&on, &shares, &batch(&on, &[1, 2, 3], &[2, 3], 16, 0, 0).unwrap(), 0);
}

#[test]
fn a_packed_batch_takes_few_along() {
    let (mut world, meter) = (World::new(5, Seeds::Fixed("wipe")), &mut Meter::new(5));
    let on = world.keygen(meter, &world.committee(2, 1, 0, 5), 0).ok().unwrap();
    let shares = Vec::from_iter(world.nodes.iter_mut().map(|node| node.share.take().unwrap()));
    signing(&on, &shares, &batch(&on, &[1, 2, 3, 4, 5], &[1, 2], 16, 2, 3).unwrap(), 2);
}

/// The phases of a four-round desk up to their end.
fn four(mut desk: Box<FourRounds>, led: &Ready, ready: &mut [Ready], begun: Begun<Short>) {
    let (mut parties, mut messages) = begun;
    while let Turn::Reply(reply) = step(&mut *desk, |desk| desk.round(led, &messages)).ok().unwrap() {
        messages = parties.round(&mut vec![], |p, x| some(x.round(&mut ready[p], &reply.to(p)).unwrap()));
    }
    painted(|| drop((parties, desk)));
}

/// The same in six rounds.
fn six(mut desk: Box<Online>, led: &Ready, ready: &mut [Ready], begun: Begun<Long>) {
    let (mut parties, mut messages) = begun;
    while let Turn::Reply(reply) = step(&mut *desk, |desk| desk.round(led.batch(), &messages)).ok().unwrap() {
        messages = parties.round(&mut vec![], |p, x| some(x.round(&mut ready[p], &reply.to(p)).unwrap()));
    }
    painted(|| drop((parties, desk)));
}

/// A batch whose holders are the first three places, with this helper among them, and all kinds of phase on it. The
/// coordinator takes the first attempt as void.
fn signing(on: &Shared, shares: &[Share], task: &Task, helper: usize) {
    let (n, seeds) = (task.group.size(), Seeds::Fixed("wipe"));
    let (mut desk, bytes) = started(|| Desk::start(on, task, [[1; 64], [2; 64]], true).unwrap());
    let source = |p| Source::new(&seeds.get("wipe", p, 2), &[p as u8; 64], 0);
    let start = |p| Prepare::start(&shares[p], &bytes, &source(p)).unwrap();
    let ((mut parties, mut messages), mut ready) =
        (Parties::start(n, &Vec::from_iter(0..n), start), Vec::new());
    let mut led = loop {
        match step(&mut *desk, |desk| desk.round(&messages)).ok().unwrap() {
            Turn::Reply(reply) => messages = parties.round(&mut ready, |p, x| x.round(&reply.to(p)).unwrap()),
            Turn::Done(mut batch, reply) => {
                let terms = parties.round(&mut ready, |p, x| x.round(&reply.to(p)).unwrap());
                batch.attempts[0] = None;
                break painted(|| Box::new(desk.collect(batch, &terms).ok().unwrap()));
            }
        }
    };
    few("a batch");
    let (left, set, message) = (led.batch().left(), &task.group.old, framed(b"", b"m"));
    let signers = Vec::from_iter((0..3).filter(|&p| p != helper));
    let (desk, request) = started(|| FourRounds::start(&mut led, set, &left[..4], &message).unwrap());
    let begun = Parties::start(3, &signers, |p| ready[p].sign_short(&request, &message).unwrap());
    four(desk, &led, &mut ready, begun);
    few("four rounds");
    let (desk, request) = started(|| FourRounds::key_file(&mut led, set, &left[4..7], on, &[]).unwrap());
    let begun = Parties::start(3, &signers, |p| ready[p].sign_own_file(&request, &shares[p], &[]).unwrap());
    four(desk, &led, &mut ready, begun);
    few("four rounds on a key file");
    let begin = |ready: &mut [Ready], request: &[u8]| {
        Parties::start(3, &[0, 1, 2], |p| {
            let start = if p == helper { Ready::help_long } else { Ready::sign_long };
            start(&mut ready[p], request, &message).unwrap()
        })
    };
    let (desk, request) = started(|| long(&mut led, set, &left[7..9], &message).unwrap());
    let begun = begin(&mut ready, &request);
    six(desk, &led, &mut ready, begun);
    few("six rounds");
    let (desk, request) = started(|| long_key_file(&mut led, set, &left[9..11], on, &[]).unwrap());
    let begun = Parties::start(3, &[0, 1, 2], |p| {
        let start = if p == helper { Ready::help_own_file_long } else { Ready::sign_own_file_long };
        start(&mut ready[p], &request, &shares[p], &[]).unwrap()
    });
    six(desk, &led, &mut ready, begun);
    few("six rounds on a key file");
    // Rounds that fail: silence at the coordinator, a false form at one signer and false tags at the others.
    let (mut short, request) = started(|| FourRounds::start(&mut led, set, &left[11..13], &message).unwrap());
    let mut first = started(|| ready[signers[0]].sign_short(&request, &message).unwrap()).0;
    let (mut desk, request) = started(|| long(&mut led, set, &left[13..], &message).unwrap());
    let mut parties = begin(&mut ready, &request).0;
    assert!(step(&mut *short, |desk| desk.round(&led, &[None, None, None])).is_err());
    assert!(
        step(&mut *desk, |desk| desk.round(led.batch(), &[None, Some(vec![1]), Some(vec![0; 9])])).is_err()
    );
    assert!(step(&mut *first, |phase| phase.round(&mut ready[signers[0]], &[0])).is_err());
    for (p, phase) in parties.0.iter_mut().flatten().enumerate() {
        assert!(step(&mut **phase, |phase| phase.round(&mut ready[p], &[0; 68])).is_err());
    }
    ready.iter_mut().for_each(|own| step(own, |_| ()));
    painted(|| drop((short, first, desk, parties, ready, led)));
    few("rounds that fail, and the end of a batch");
}

#[test]
fn key_generation_wipes_the_echo_that_it_does_not_send() {
    let world = World::new(3, Seeds::Fixed("wipe"));
    let (committee, seen) = (world.committee(2, 1, 0, 3), Cell::new(0));
    let went = |tag| HALVES.with_borrow(|(kept, _)| kept.contains(&tag));
    painted(|| drop(black_box([7u8; 64].to_vec())));
    assert!(went([7; 32]), "the search sees such a block");
    let (desk, task) = started(|| Keying::keygen(&committee, true).unwrap());
    let source = |i| Source::new(&world.seeds.get("wipe", i, 0), &[i as u8; 64], 0);
    let make = |i: usize| {
        KeyGen::start(&committee, world.nodes[i].kem[..].try_into().unwrap(), &task, &source(i)).unwrap()
    };
    key_run(desk, 3, make, |party, reply| {
        let step = party.round(reply).unwrap();
        // Majority Moulin forms this echo for round 28, in which the tag test starts.
        for (round, tag) in [0, 1].map(|to| party.stored_tag(to)) {
            seen.set(seen.get() + usize::from(round == 28));
            assert!(round != 28 || !went(tag));
        }
        some(step)
    });
    assert_eq!(seen.get(), 6);
}

/// Earlier calls of a step write over much of the paint, so the sizes show some places better.
#[test]
fn places_that_can_be_empty_are_small() {
    let (mut world, meter) = (World::new(6, Seeds::Fixed("wipe")), &mut Meter::new(6));
    let committee = world.committee(2, 1, 0, 3);
    let on = world.keygen(meter, &committee, 0).ok().unwrap();
    let task = batch(&on, &[1, 2, 3], &[2, 3], 4, 0, 0).unwrap();
    let led = world.prepare(meter, &on, 0, &task).ok().unwrap();
    let (request, own) =
        (led.batch().request(&led.batch().left(), b"\0\0m", &[SHORT]), &mut world.nodes[1].ready);
    let phase = own.as_mut().unwrap().sign_short(&request, b"\0\0m").unwrap().0;
    let word = size_of::<usize>();
    assert_eq!([led.guard_place(), phase.waiting_place()], [word, 2 * word]);
    world.reshare(meter, &on, 0, &[1, 2], &world.committee(2, 1, 3, 3), 3).ok().unwrap();
    assert_eq!(world.nodes[0].reshare.as_ref().unwrap().test_place(), word);
    assert_eq!(size_of::<coordinator::Keying>(), 4 * word);
    assert_eq!(size_of::<keygen::KeyGen>(), size_of::<moulin_majority::keygen::KeyGen>() + 2 * word);
}
