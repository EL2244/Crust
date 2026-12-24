//! What a state holds in line, where a move or an emptied place leaves it behind with no wipe, and the old
//! bytes of the stack that an empty place takes along.
#![allow(unsafe_code, clippy::result_large_err)]
mod common;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

use common::keyed;
use common::run::World;
use harness::seed::{Seeds, fixed};
use moulin_core::field::{Fp, P, Scalar};
use moulin_core::hash::Digest;
use moulin_core::pack::{Vector, write_values};
use moulin_core::secret::Secret;
use moulin_majority::channel::{Channel, Entry, Message};
use moulin_majority::committee::{Committee, Shared, Task};
use moulin_majority::coordinator::{self, Turn};
use moulin_majority::ext::kem_key;
use moulin_majority::host::{self, Kept, Keyed, Keys, Led, Ready, StoreKey, ToGive, ToMake, ToTake};
use moulin_majority::open::own_symbols;
use moulin_majority::packed::{Desk, Packed};
use moulin_majority::plain::Plain;
use moulin_majority::prepare::{Early, Either, Outputs, Program};
use moulin_majority::sealed::{KeyGen, Keying, Prepare, Preparing, Reshare, Source};
use moulin_majority::sign::Batch;
use moulin_majority::suite::D;
use moulin_majority::wire::{Field, Landed, Route, TAG};
use moulin_majority::{Abort, Step, key_file};

/// The count of elements of K that the bytes of the value itself can hold: runs of D words from 2^24 to P.
fn elements<T>(value: &T) -> usize {
    let at = (value as *const T).cast::<u64>();
    // SAFETY: each word lies inside the value, whose type is aligned to words.
    let words = Vec::from_iter((0..size_of::<T>() / 8).map(|i| unsafe { at.add(i).read_volatile() }));
    words.split(|&x| x < 1 << 24 || x >= P).map(|run| run.len() / D).sum()
}

/// Whether the bytes of the value itself hold the start of the seed.
fn holds<T>(value: &T, seed: &[u8]) -> bool {
    let at = (value as *const T).cast::<u8>();
    // SAFETY: each byte lies inside the value.
    let bytes = Vec::from_iter((0..size_of::<T>()).map(|i| unsafe { at.add(i).read_volatile() }));
    bytes.windows(16).any(|w| w == &seed[..16])
}

fn source(i: usize) -> Source {
    Source::new(&[i as u8; 64], &[128 + i as u8; 64], 0)
}

thread_local! {
    static IN_PROGRAM: Cell<usize> = const { Cell::new(0) };
}

/// A program that notes the most elements in the box of its engine.
struct Watched(Either);

impl Program for Watched {
    fn new(task: &Task) -> Self {
        Self(Either::new(task))
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        let step = self.0.step(e, landed);
        let found = match &self.0 {
            Either::Plain(plain) => elements::<Plain>(plain),
            Either::Packed(packed) => elements::<Packed>(packed),
        };
        IN_PROGRAM.set(IN_PROGRAM.get().max(found));
        step
    }

    fn outputs(self) -> Outputs {
        self.0.outputs()
    }
}

/// The most elements that a party of this batch or its program holds in line after any step.
fn most_in_a_batch(t: usize, n: usize, [k, w]: [usize; 2]) -> usize {
    let (world, on) = keyed("wipe", t, n);
    let task = Task::batch(&on, &Vec::from_iter(1..=n as u8), 4, k, w).unwrap();
    let mut desk: Preparing = Preparing::start(&on, task.clone(), [[1; 64], [2; 64]], true).0;
    let share = |i: usize| world.nodes[i].share.as_ref().unwrap();
    let start = |i| Prepare::<Watched>::start_on(share(i), task.clone(), &source(i)).unwrap();
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..n).map(start).map(|(x, m)| (x, Some(m))).unzip();
    let (mut most, mut left) = (0, vec![false; n]);
    loop {
        let before = desk.group().old.clone();
        let (reply, done) = match desk.round(&messages).ok().unwrap() {
            Turn::Reply(reply) => (reply, false),
            Turn::Done(_, reply) => (reply, true),
        };
        let mut sent = vec![None; n];
        for (place, i) in before.iter().map(|&index| index as usize - 1).enumerate() {
            if !left[i] {
                let step = parties[i].round(&reply.to(place)).unwrap();
                left[i] = matches!(step, Step::Done(..));
                let (Step::Send(message) | Step::Done(_, message)) = step;
                sent[i] = Some(message);
            }
        }
        most = parties.iter().map(elements).fold(most, usize::max);
        if done {
            return most.max(IN_PROGRAM.take());
        }
        messages = desk.group().old.iter().map(|&index| sent[index as usize - 1].take()).collect();
    }
}

#[test]
fn the_search_sees_an_element() {
    let mut words = [P - 1; 2 * D + 1];
    words[D] = 0;
    assert_eq!(elements(&words), 2);
    words[0] = P;
    assert_eq!(elements(&words), 1);
}

#[test]
fn a_plain_batch_holds_no_element_in_line() {
    assert_eq!(most_in_a_batch(3, 3, [0, 0]), 0);
}

/// The one element is the coin sigma, which is public.
#[test]
fn a_packed_batch_holds_its_coin_alone_in_line() {
    assert_eq!(most_in_a_batch(3, 5, [2, 3]), 1);
}

#[test]
fn key_generation_holds_no_element_in_line() {
    let (world, on) = keyed("wipe", 3, 3);
    let (mut desk, task) = Keying::keygen(&on.committee, true);
    let kem = |i: usize| world.nodes[i].kem[..].try_into().unwrap();
    let start = |i| KeyGen::start(&on.committee, kem(i), &task, &source(i)).unwrap();
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..3).map(start).map(|(x, m)| (x, Some(m))).unzip();
    let mut rounds = 0;
    while let Ok(Turn::Reply(reply)) = desk.round(&messages) {
        for (place, party) in parties.iter_mut().enumerate() {
            let (Step::Send(message) | Step::Done(_, message)) = party.round(&reply.to(place)).unwrap();
            messages[place] = Some(message);
            assert_eq!(elements(party), 0, "after reply {}", rounds + 1);
        }
        rounds += 1;
    }
    assert!(rounds > 22, "the run passes the check");
}

#[test]
fn no_seed_lies_in_line() {
    let (world, on) = keyed("wipe", 3, 3);
    let kem = |i: usize| -> &[u8; 64] { world.nodes[i].kem[..].try_into().unwrap() };
    let next = world.committee(3, 3, 3);
    assert!(holds(&([0u8; 5], *kem(0)), kem(0)), "the search finds a copy");
    let task = Keying::keygen(&on.committee, true).1;
    assert!(!holds(&KeyGen::start(&on.committee, kem(0), &task, &source(0)).unwrap().0, kem(0)));
    let (task, share) = (Keying::reshare(&on, &[1, 2, 3], &next, true).unwrap().1, &world.nodes[0].share);
    let old = Reshare::give(share.as_ref().unwrap(), &next, kem(0), &task, &source(0)).unwrap().0;
    let new = Reshare::take(&on, &next, kem(3), &task, &source(3)).unwrap().0;
    assert!(!holds(&old, kem(0)) && !holds(&new, kem(3)));
    // The bytes of an ML-KEM seed serve as a store key and as a seed of wide masks.
    assert!(!holds(&StoreKey::new(kem(1)).unwrap(), kem(1)));
    let keys = Keys::read(&store_key(0), &Keys::given(&store_key(0), kem(1), kem(2), 0)).unwrap();
    assert!(!holds(&keys, kem(1)) && !holds(&keys, kem(2)));
    let (task, strings) = (Task::batch(&on, &[1, 2, 3], 4, 0, 0).unwrap(), [*kem(1), *kem(2)]);
    let desk: Preparing = Preparing::start(&on, task, strings, true).0;
    assert!(!holds(&desk, kem(1)) && !holds(&desk, kem(2)));
}

const PAINT: u8 = 0xa5;
/// The numbers of two runs in which a plain and a packed batch have a void attempt.
const VOID: [u64; 2] = [296, 25];
/// Padding, or one unused word.
const MOST: usize = 8;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    /// The longest run of paint so far, and the size of the value or block that held it.
    static LONGEST: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    /// The start of a secret, and the count of values and blocks that held it.
    static SOUGHT: Cell<(u128, usize)> = const { Cell::new((0, 0)) };
    /// The bytes that this thread has freed.
    static FREED: Cell<usize> = const { Cell::new(0) };
}

fn search(at: *const u8, size: usize) {
    let ((sought, found), mut last, mut here) = (SOUGHT.get(), 0, false);
    let (mut run, mut longest) = (0, 0);
    for i in 0..size {
        // SAFETY: the callers give the start and the size of a live value or block.
        let byte = unsafe { at.add(i).read_volatile() };
        run = if byte == PAINT { run + 1 } else { 0 };
        longest = longest.max(run);
        last = last << 8 | byte as u128;
        here |= sought != 0 && last == sought;
    }
    LONGEST.set(LONGEST.get().max((longest, size)));
    SOUGHT.set((sought, found + here as usize));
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
        }
        let _ = FREED.try_with(|freed| freed.set(freed.get() + layout.size()));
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

/// Parties that have started, each in a block of its own, and their first messages.
fn started<S>(n: usize, start: impl Fn(usize) -> (S, Vec<u8>)) -> (Vec<Box<S>>, Vec<Option<Vec<u8>>>) {
    let apart = |(state, message)| (Box::new(state), Some(message));
    let (mut states, messages): (Vec<Box<S>>, _) = (0..n).map(|i| painted(|| apart(start(i)))).unzip();
    states.iter_mut().for_each(|state| step(&mut **state, |_| ()));
    (states, messages)
}

/// The coordinator after its start, in a block of its own, and what it sends first.
fn leading<S>(start: impl FnOnce() -> (S, Vec<u8>)) -> (Box<S>, Vec<u8>) {
    let apart = |(state, message)| (Box::new(state), message);
    let (mut state, message): (Box<S>, _) = painted(|| apart(start()));
    step(&mut *state, |_| ());
    (state, message)
}

fn few(what: &str) {
    within(MOST, what);
}

fn within(most: usize, what: &str) {
    let (longest, size) = LONGEST.take();
    assert!(longest <= most, "{what}: {longest} old bytes in a value or block of {size}");
}

fn store_key(i: usize) -> StoreKey {
    StoreKey::new(&fixed("store", i as u64)).unwrap()
}

fn fresh(world: &World, i: usize, run: u64) -> Source {
    Source::new(&world.seeds.get("host", i, run), world.nodes[i].hedge[..].try_into().unwrap(), 0)
}

/// The record of the keys of machine i, bound to this committee, under the store key of place p.
fn record(world: &World, [i, p]: [usize; 2], on: &Committee, tr: Option<&Digest>) -> Entry {
    let [kem, hedge] = [&world.nodes[i].kem, &world.nodes[i].hedge].map(|seed| seed[..].try_into().unwrap());
    let (key, index) = (store_key(p), (1..=on.n() as u8).find(|&j| on.key(j) == kem_key(kem)).unwrap());
    Keys::bind((&key, &Keys::given(&key, kem, hedge, host::order(on))), on, index, tr).unwrap()
}

/// The keys, read back.
fn bound(world: &World, i: usize, on: &Committee, tr: Option<&Digest>) -> Keys {
    Keys::read(&store_key(i), &record(world, [i, i], on, tr)).unwrap()
}

/// The start of key generation at machine i.
fn making(world: &World, i: usize, on: &Committee, task: &[u8]) -> (host::Keying, Vec<u8>) {
    let (approved, keys) = (&mut Some(ToMake { to: on.hash() }), bound(world, i, on, None));
    host::Keying::make(approved, on, (&keys, None), task, fresh(world, i, 0)).unwrap()
}

type Held = Vec<(Box<Kept>, Digest)>;

/// What a party gets of the last reply.
type Last = fn(Vec<u8>) -> Option<Vec<u8>>;

/// A run that makes or moves a key.
fn key_run(
    mut desk: Box<Keying>,
    n: usize,
    (start, keys): (impl Fn(usize) -> (host::Keying, Vec<u8>), impl Fn(usize) -> Entry),
    last: Last,
) -> (Shared, Held) {
    let ((mut parties, mut messages), mut shares) = (started(n, start), Vec::new());
    loop {
        few("a round of a key run");
        match step(&mut *desk, |desk| desk.round(&messages)).unwrap() {
            Turn::Reply(reply) => (0..n).for_each(|p| {
                let (party, reply, key) = (&mut *parties[p], reply.to(p), store_key(p));
                messages[p] = step(party, |party| party.round(&reply)).ok().map(|next| match next {
                    Keyed::Send(message) | Keyed::Leave(message) => message,
                    Keyed::Store => {
                        let bytes = party.record(&key, (&keys(p), None)).unwrap();
                        shares.push((p, Box::new(Kept::read(&key, &bytes).unwrap())));
                        step(party, |party| party.stored(&key, &bytes).unwrap())
                    }
                });
            }),
            Turn::Done(on, reply) => {
                // The coordinator's ended run leaves the places of two boxes unused.
                within(2 * MOST, "the coordinator's last round");
                let mut mark =
                    |p: usize| step(&mut *parties[p], |party| party.confirm(&last(reply.to(p))?).ok());
                let held = shares.into_iter().filter_map(|(p, kept)| Some((kept, mark(p)?))).collect();
                painted(|| drop(parties));
                few("the end of a key run");
                painted(|| drop(desk));
                within(2 * MOST, "the coordinator's ended run");
                return (on, held);
            }
        }
    }
}

/// A batch of four attempts on the first n parties.
fn batch(world: &World, on: &Shared, held: &Held, [n, k, w]: [usize; 3], run: u64) -> (Led, Vec<Ready>) {
    let set = Vec::from_iter(1..=n as u8);
    let (mut desk, task) =
        leading(|| host::Preparing::start(on, &set, [4, k, w], &[[1; 64], [2; 64]]).unwrap());
    let keys = Vec::from_iter((0..n).map(|p| bound(world, p, &on.committee, None)));
    let start = |p: usize| host::Prepare::start(&held[p].0, &keys[p], &task, fresh(world, p, run)).unwrap();
    let ((mut parties, mut messages), mut ready) = (started(n, start), Vec::with_capacity(n));
    loop {
        let places = desk.parties().len();
        let (reply, led) = match step(&mut *desk, |desk| desk.round(&messages)).ok().unwrap() {
            Turn::Reply(reply) => (reply, None),
            Turn::Done(led, reply) => (reply, Some(led)),
        };
        for p in 0..places {
            let mut next = |party: &mut host::Prepare| match party.round(&reply.to(p)).ok()? {
                Step::Send(message) => Some(message),
                Step::Done(own, message) => {
                    ready.extend(own.map(|own| *own));
                    Some(message)
                }
            };
            messages[p] = step(&mut *parties[p], &mut next);
        }
        messages.truncate(desk.parties().len());
        if let Some(mut led) = led {
            painted(|| drop((parties, desk)));
            assert!(step(&mut led, |led| led.complaints(&[]).is_none()));
            return (led, ready);
        }
    }
}

/// One phase on all attempts that are left, for a message or for the key file. It gives the signatures.
fn phase(led: &mut Led, ready: &mut [Ready], held: &Held, file: bool) -> Vec<Vec<u8>> {
    let left = led.left();
    let ask = || if file { led.ask_key_file(&left, &[]) } else { led.ask(&left, b"c", b"m") }.unwrap();
    let ((mut desk, request), mut phases, mut messages) = (leading(ask), Vec::new(), Vec::new());
    for (p, own) in ready.iter_mut().enumerate() {
        let ((kept, mark), key) = (&held[p], store_key(p));
        let (phase, first) = *step(own, |own| {
            Box::new(match file {
                true => own.sign_key_file(kept, &key, mark, &request).unwrap(),
                false => own.sign(&kept.public().name, &request, b"c", b"m").unwrap(),
            })
        });
        phases.push(phase);
        messages.push(Some(first));
    }
    loop {
        match step(&mut *desk, |desk| led.round(desk, &messages)).ok().unwrap() {
            Turn::Done(signatures, _) => {
                painted(|| drop((phases, desk)));
                return signatures;
            }
            Turn::Reply(reply) => (0..ready.len()).for_each(|p| {
                let next = step(&mut phases[p], |phase| ready[p].round(phase, &reply.to(p)).unwrap());
                let (Step::Send(message) | Step::Done((), message)) = next;
                messages[p] = Some(message);
            }),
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
    let world = World::new(10, Seeds::Fixed("host"));
    let (old, new) = (world.committee(3, 0, 5), world.committee(3, 5, 3));
    let (desk, task) = leading(|| Keying::keygen(&old, true));
    let (on, held) =
        key_run(desk, 5, (|i| making(&world, i, &old, &task), |i| record(&world, [i, i], &old, None)), Some);
    few("key generation");
    for (form, run, what) in [([3, 0, 0], VOID[0], "a plain batch"), ([5, 2, 3], VOID[1], "a packed batch")] {
        let (mut led, mut ready) = batch(&world, &on, &held, form, run);
        assert!(led.left().len() < 4, "an attempt is void");
        few(what);
        phase(&mut led, &mut ready, &held, false);
        few("a phase");
        painted(|| drop((ready, led)));
        few("the end of a batch");
    }
    // A failed test in a phase drops the batch.
    let (mut led, mut ready) = batch(&world, &on, &held, [3, 0, 0], 1);
    let request = led.ask(&led.left()[..1], b"c", b"m").unwrap().1;
    let mut failing = ready[0].sign(&on.name, &request, b"c", b"m").unwrap().0;
    assert!(step(&mut ready[0], |own| own.round(&mut failing, &[1]).is_err()));
    few("a failed phase");
    let (mut led, mut ready) = batch(&world, &on, &held, [3, 0, 0], 2);
    let file = key_file::write(&on, &[], &phase(&mut led, &mut ready, &held, true)[0]);
    few("a key file");
    let (desk, task) = leading(|| Keying::reshare(&on, &[1, 2, 3], &new, true).unwrap());
    let from = [on.name, old.hash(), on.key.tr()];
    let start = |p: usize| match p < 3 {
        true => {
            let approved = &mut Some(ToGive { name: on.name, to: new.hash() });
            let keys = bound(&world, p, &old, None);
            host::Keying::give((&held[p].0, approved), &new, &keys, &task, fresh(&world, p, 3)).unwrap()
        }
        false => {
            let approved = &mut Some(ToTake { from, to: new.hash() });
            let keys = (&bound(&world, p + 2, &new, Some(&from[2])), None);
            host::Keying::take((&file, approved), &new, keys, &task, fresh(&world, p + 2, 3)).unwrap()
        }
    };
    key_run(desk, 6, (start, |p| record(&world, [p + 2, p], &new, Some(&from[2]))), Some);
    few("a resharing");
}

/// The bytes on the heap that a value holds.
fn heap<T>(value: T) -> usize {
    FREED.set(0);
    drop(value);
    FREED.take()
}

/// An erased phase holds the lists of its parties and no more.
#[test]
fn a_phase_that_fails_or_ends_is_erased() {
    let world = World::new(3, Seeds::Fixed("host"));
    let (desk, task) = leading(|| Keying::keygen(&world.committee(3, 0, 3), true));
    let first = world.committee(3, 0, 3);
    let (on, held) = key_run(
        desk,
        3,
        (|i| making(&world, i, &first, &task), |i| record(&world, [i, i], &first, None)),
        Some,
    );
    let empty = heap(Task::batch(&on, &[1, 2, 3], 4, 0, 0).unwrap().group);
    // Party 1 gets a false reply before each round from 2 to 6, and the last run has none.
    for turns in 0..6 {
        let (mut led, mut ready) = batch(&world, &on, &held, [3, 0, 0], 2);
        let left = led.left();
        let (mut desk, request) = led.ask(&left[1..], b"c", b"m").unwrap();
        let starts = ready.iter_mut().map(|own| own.sign(&on.name, &request, b"c", b"m").unwrap());
        let (mut phases, mut messages): (Vec<_>, Vec<_>) = starts.map(|(x, m)| (x, Some(m))).unzip();
        let beside = batch(&world, &on, &held, [3, 0, 0], 2).0.ask(&left[..1], b"c", b"m").unwrap().1;
        let mut beside = [0, 1].map(|p| ready[p].sign(&on.name, &beside, b"c", b"m").unwrap().0);
        for _ in 0..turns {
            let Ok(Turn::Reply(reply)) = led.round(&mut desk, &messages) else {
                panic!("six rounds on these seeds")
            };
            for p in 0..3 {
                let step = ready[p].round(&mut phases[p], &reply.to(p)).unwrap();
                let (Step::Send(message) | Step::Done((), message)) = step;
                messages[p] = Some(message);
            }
        }
        assert_eq!(ready[1].round(&mut phases[2], &[1]).err(), Some(Abort::Task));
        let failed = ready[0].round(&mut phases[0], &[1]).err();
        assert_eq!(failed, Some(if turns < 5 { Abort::Malformed } else { Abort::OutOfTurn }));
        assert_eq!(ready[0].round(&mut phases[0], &[1]).err(), Some(Abort::OutOfTurn));
        let sizes = Vec::from_iter(phases.into_iter().map(heap));
        assert_eq!(sizes[0], empty);
        assert!(sizes[1..].iter().all(|&size| if turns < 5 { size > 10_000 } else { size == empty }));
        // A phase beside it is erased once it meets the dropped batch.
        let late = ready[0].round(&mut beside[0], &[0; 4]).err();
        assert!((late == Some(Abort::OutOfTurn)) == (turns < 5));
        let [first, second] = beside.map(heap);
        assert!(first == empty && second > 10_000);
    }
}

/// The same run gives the same mark, so a first run tells what to seek.
#[test]
fn a_mark_stays_in_no_state_or_freed_block() {
    let world = World::new(3, Seeds::Fixed("host"));
    let on = world.committee(3, 0, 3);
    let run = |last: Last| {
        let (desk, task) = leading(|| Keying::keygen(&on, true));
        key_run(desk, 3, (|i| making(&world, i, &on, &task), |i| record(&world, [i, i], &on, None)), last).1
    };
    let mark = run(Some)[0].1;
    let sought = u128::from_be_bytes(mark[..16].try_into().unwrap());
    SOUGHT.set((sought, 0));
    painted(|| drop(black_box(Box::new(mark))));
    assert_eq!(SOUGHT.replace((sought, 0)).1, 1, "the search finds a copy");
    assert_eq!(run(Some)[0].1, mark);
    assert!(run(|reply| Some(reply[..4].to_vec())).is_empty() && run(|_| None).is_empty());
    assert_eq!(SOUGHT.take().1, 0);
}

/// The start of a secret, as the search reads it.
fn start_of(bytes: &[u8]) -> u128 {
    u128::from_be_bytes(bytes[..16].try_into().unwrap())
}

/// Whether the stack below this call holds the start of a secret.
#[inline(never)]
fn on_the_stack(sought: u128) -> bool {
    let mut room = std::mem::MaybeUninit::<[u8; 1 << 17]>::uninit();
    SOUGHT.set((sought, 0));
    search(black_box(room.as_mut_ptr()).cast(), 1 << 17);
    SOUGHT.take().1 > 0
}

/// The last message of a key run, when the share is never stored.
#[test]
fn a_last_message_that_never_left_stays_in_no_freed_block() {
    let world = World::new(3, Seeds::Fixed("host"));
    let on = world.committee(3, 0, 3);
    let run = || {
        let (mut desk, task) = Keying::keygen(&on, true);
        let starts = (0..3).map(|i| making(&world, i, &on, &task));
        let (mut parties, mut messages): (Vec<_>, Vec<_>) = starts.map(|(x, m)| (x, Some(m))).unzip();
        loop {
            let Ok(Turn::Reply(reply)) = desk.round(&messages) else { panic!("a key on these seeds") };
            for p in 0..3 {
                match painted(|| parties[p].round(&reply.to(p))).unwrap() {
                    Keyed::Send(message) | Keyed::Leave(message) => messages[p] = Some(message),
                    Keyed::Store => {
                        let stored =
                            parties[p].record(&store_key(p), (&record(&world, [p, p], &on, None), None));
                        return (parties.swap_remove(p), stored.unwrap());
                    }
                }
            }
        }
    };
    let (mut party, stored) = run();
    let last = party.stored(&store_key(0), &stored).unwrap();
    // The view tags come first, and the sealed echo last.
    for sought in [start_of(&last), start_of(&last[last.len() - 16..])] {
        SOUGHT.set((sought, 0));
        painted(|| drop(black_box(last.clone())));
        assert_eq!(SOUGHT.replace((sought, 0)).1, 1, "the search finds a copy");
        let (mut sent, kept) = (run().0, run().0);
        let message = painted(|| sent.stored(&store_key(0), &stored));
        painted(|| drop((sent, kept)));
        assert!(message.is_ok() && SOUGHT.take().1 == 0);
    }
}

#[test]
fn the_seeds_of_a_host_stay_in_no_freed_block_or_frame() {
    let (world, key, fresh) =
        (World::new(3, Seeds::Fixed("host")), store_key(0), Box::new(fixed::<64>("fresh", 0)));
    let stored = Keys::draw(&key, &fresh, 0).unwrap();
    let drawn = Keys::read(&key, &stored).unwrap();
    let others = world.committee(3, 0, 3);
    let on = Committee::new(3, &[drawn.public(), others.key(2).to_vec(), others.key(3).to_vec()], &[0; 96])
        .unwrap();
    let (task, record) = (Keying::keygen(&on, true).1, Keys::bind((&key, &stored), &on, 1, None).unwrap());
    let make = || {
        let keys = Keys::read(&key, &record).unwrap();
        let (approved, source) =
            (&mut Some(ToMake { to: on.hash() }), Source::new(&[9; 64], keys.hedge(), 0));
        drop(host::Keying::make(approved, &on, (&keys, None), &task, source).unwrap());
    };
    let calls: [&dyn Fn(); 8] = [
        &|| drop(Keys::replace((&key, &stored), &others)),
        &|| drop(Keys::draw(&key, &fresh, 0)),
        &|| drop(Keys::read(&key, &stored)),
        &|| drop(Keys::bind((&key, &stored), &on, 1, None)),
        &|| drop(Keys::bind((&key, &stored), &on, 2, None)),
        &|| drop(Keys::moved((&key, &stored), &key)),
        &|| drop(drawn.public()),
        &make,
    ];
    for sought in [start_of(drawn.kem_seed()), start_of(drawn.hedge()), start_of(&fresh[..])] {
        for (n, call) in calls.iter().enumerate() {
            SOUGHT.set((sought, 0));
            painted(call);
            assert_eq!((SOUGHT.take().1, on_the_stack(sought)), (0, false), "call {n}");
        }
    }
}

/// Calls below the module host take the strings by value, so copies stay in the frames of their callers.
#[test]
fn the_strings_of_a_coordinator_stay_in_no_freed_block_and_at_a_host_in_no_frame() {
    let (_, on) = keyed("wipe", 3, 3);
    let strings = Box::new([fixed::<64>("strings", 0), fixed("strings", 1)]);
    let task = || Task::batch(&on, &[1, 2, 3], 4, 0, 0).unwrap();
    let starts: [&dyn Fn() -> Box<dyn std::any::Any>; 3] = [
        &|| Box::new(host::Preparing::start(&on, &[1, 2, 3], [4, 0, 0], &strings).unwrap()),
        &|| Box::new(<Preparing>::start(&on, task(), *strings, true)),
        &|| Box::new(<coordinator::Preparing>::start_on(&on, task(), *strings)),
    ];
    #[inline(never)]
    fn copy(strings: &[[u8; 64]; 2]) {
        black_box(&mut ([0u8; 4_096], *strings, [0u8; 4_096]));
    }
    for sought in strings.iter().map(|string| start_of(string)) {
        copy(&strings);
        assert!(on_the_stack(sought), "the search finds a copy");
        for (n, start) in starts.iter().enumerate() {
            let desk = painted(start);
            assert!(n > 0 || !on_the_stack(sought));
            SOUGHT.set((sought, 0));
            painted(|| drop(desk));
            assert_eq!(SOUGHT.take().1, 0, "start {n}");
        }
    }
}

/// A batch at a host holds nothing once it has failed or ended.
#[test]
fn a_batch_that_fails_or_ends_is_dropped() {
    let world = World::new(5, Seeds::Fixed("host"));
    let old = world.committee(3, 0, 5);
    let (desk, task) = leading(|| Keying::keygen(&old, true));
    let (on, held) =
        key_run(desk, 5, (|i| making(&world, i, &old, &task), |i| record(&world, [i, i], &old, None)), Some);
    let (mut desk, task) =
        host::Preparing::start(&on, &[1, 2, 3, 4, 5], [4, 2, 3], &[[1; 64], [2; 64]]).unwrap();
    let keys = |p| bound(&world, p, &old, None);
    let start = |p: usize| host::Prepare::start(&held[p].0, &keys(p), &task, fresh(&world, p, 1)).unwrap();
    let mut failing = start(0).0;
    assert_eq!(failing.round(&[1]).err(), Some(Abort::Malformed));
    assert!(heap(failing) == 0 && heap(start(0).0) > 10_000);
    let starts = (0..5).map(start).map(|(x, m)| (Some(x), Some(m)));
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = starts.unzip();
    while parties.iter().any(Option::is_some) {
        let places = desk.parties().len();
        let (Turn::Reply(reply) | Turn::Done(_, reply)) = desk.round(&messages).ok().unwrap();
        for p in 0..places {
            let Some(party) = &mut parties[p] else { continue };
            messages[p] = Some(match party.round(&reply.to(p)).unwrap() {
                Step::Send(message) => message,
                Step::Done(_, message) => {
                    assert_eq!(heap(parties[p].take()), 0, "place {p}");
                    message
                }
            });
        }
        messages.truncate(desk.parties().len());
    }
}

/// A party's points of its own symbols, and the symbols, with true pieces and with a false one.
#[test]
fn own_symbols_stay_in_no_freed_block() {
    let world = World::new(5, Seeds::Fixed("host"));
    let ch = Channel::new(Task::keygen(&world.committee(3, 0, 5)).group, 0, Secret::new(vec![0; 5 * 64]));
    let (count, f) = (40, ch.group.f as i64);
    // Column g lies on the polynomial a + b X^f.
    let row = |x: i64| {
        Vec::from_iter((0..count).map(|g| Fp::small(1_000_003 * (g + 7) + (g + 99) * x.pow(f as u32))))
    };
    let start = |row: &[Fp]| {
        let bytes = Vec::from_iter(row[..2].iter().flat_map(|x| x.value().to_le_bytes()));
        u128::from_be_bytes(bytes.try_into().unwrap())
    };
    let (own, symbols, form) = (row(1), row(0), [Vector::of::<Fp>(count as usize * (f as usize + 1))]);
    for spoiled in [0, 1] {
        let mut reply = vec![0; 4];
        for x in 2..6 {
            let mut row = row(x);
            row[9] = row[9] + Fp::small(spoiled * (x == 5) as i64);
            reply.extend(write_values(&row).into_iter().chain([0; TAG]));
        }
        let field = Field::new(&ch.group, Route::Spread, b"test", &ch.group.olds(), &ch.group.olds(), &form);
        let landed = Landed::cut(vec![field], &ch.group, 0, &reply).unwrap();
        for sought in [&own, &symbols] {
            SOUGHT.set((start(sought), 0));
            painted(|| drop(black_box(sought.clone())));
            assert_eq!(SOUGHT.replace((start(sought), 0)).1, 1, "the search finds a copy");
            let fits =
                painted(|| own_symbols(&ch, &landed, &own).is_ok_and(|values| values[..] == symbols[..]));
            assert_eq!((fits, SOUGHT.take().1), (spoiled == 0, 0));
        }
    }
}

/// Earlier calls of a step write over much of the paint, so the sizes show some places better.
#[test]
fn places_that_can_be_empty_are_small() {
    fn result<S, T>(_: fn(&mut S, &[u8]) -> Result<Step<T>, Abort>) -> usize {
        size_of::<T>()
    }
    let word = size_of::<usize>();
    assert_eq!(result(host::Prepare::round), word);
    assert_eq!(size_of::<Prepare<Plain>>(), size_of::<Prepare<Packed>>());
    assert_eq!([size_of::<Either>(), size_of::<host::Keying>()], [2 * word, 6 * word]);
    assert_eq!(size_of::<Ready>(), 2 * (size_of::<Digest>() + word));
    assert_eq!(size_of::<host::Prepare>(), size_of::<Digest>() + word);
    assert!(size_of::<Led>() < size_of::<Shared>() + size_of::<Batch>());
    assert!(size_of::<coordinator::Keying>() <= 3 * word);
    assert_eq!(size_of::<Desk>(), 7 * word);
}
