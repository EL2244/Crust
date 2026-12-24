//! What a party's calls leave behind: old bytes of the stack in freed blocks, and secrets on the stack after a panic.
#![allow(unsafe_code)]
#[allow(dead_code, unused_imports)]
#[path = "../src/secret.rs"]
mod secret;
mod support;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use harness::Meter;
use moulin_majority_full::signer::*;
use support::{Group, Node};

const PAINT: u8 = 0xa5;
/// The shortest run of paint that counts. The padding after a tag has four bytes.
const RUN: usize = 4;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    /// The longest run of paint in a freed block so far, and the size of that block.
    static LONGEST: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

#[inline(never)]
fn paint() {
    black_box(&mut [PAINT; 1 << 12]);
}

fn longest(at: *const u8, size: usize, byte: u8) -> usize {
    let (mut run, mut longest) = (0, 0);
    for i in 0..size {
        // SAFETY: the callers give the start and the size of a live block, or of stack that this thread has used.
        run = if unsafe { at.add(i).read_volatile() } == byte { run + 1 } else { 0 };
        longest = longest.max(run);
    }
    longest
}

/// The allocator. The library clears the stack before each step, so the paint is laid at each call of the allocator,
/// where the next frames will lie. A block starts as zeros, one that grows always moves, and small ones are searched
/// when they go.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        if ON.try_with(Cell::get) == Ok(true) {
            paint();
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let on = ON.try_with(Cell::get) == Ok(true);
        if on && layout.size() <= 1 << 16 {
            LONGEST.set(LONGEST.get().max((longest(block, layout.size(), PAINT), layout.size())));
        }
        unsafe { System.dealloc(block, layout) };
        if on {
            paint();
        }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

fn searched<T>(call: impl FnOnce() -> T) -> T {
    ON.set(true);
    let out = call();
    ON.set(false);
    out
}

/// Carries a run to its outcome. The search covers the calls of parties, and not those of the coordinator, which
/// holds no share.
fn carry<Out: Outcome>(
    mut session: Session<Out>,
    mut nodes: Vec<&mut Node>,
    open: impl Fn(Party, &mut Node) -> Result<(Run, Vec<u8>), Error>,
) -> Result<Out, Error> {
    let (places, mut said) = (session.places().to_vec(), Vec::new());
    for (&party, node) in places.iter().zip(&mut nodes) {
        let (run, message) = searched(|| open(party, node))?;
        node.run = Some(run);
        said.push((party, message));
    }
    loop {
        let mut replies = Vec::new();
        for (party, message) in said.drain(..) {
            replies.extend(session.take_at(party, &message)?.unwrap_or_default());
        }
        let outcome = session.advance()?;
        for (party, reply) in replies {
            let node = &mut nodes[places.iter().position(|&other| other == party).unwrap()];
            match searched(|| node.signer.step(node.run.unwrap(), reply))? {
                Next::Send(message) | Next::Last(message) | Next::Reshared(message) => {
                    said.push((party, message))
                }
                Next::Report(report) => node.report = Some(report),
                Next::Ready(batch) => node.batch = Some(batch),
                _ => {}
            }
        }
        if let Some(outcome) = outcome {
            return Ok(outcome);
        }
    }
}

fn few(what: &str) {
    let (longest, size) = LONGEST.take();
    assert!(longest < RUN, "{what}: {longest} old bytes in a block of {size}");
}

#[test]
fn the_search_sees_unused_bytes() {
    #[inline(never)]
    fn empty() -> Box<Option<[u8; 256]>> {
        let mut place = None;
        black_box(&mut place);
        black_box(Box::new(place))
    }
    searched(|| {
        drop(black_box(vec![0u8; 8]));
        drop(empty());
    });
    assert!(LONGEST.take().0 >= 64);
}

#[test]
fn a_tidy_list_wipes_each_block_that_it_leaves() {
    for room in [0, 3] {
        let (mut tidy, mut plain) = (secret::Tidy::with_capacity(room), Vec::with_capacity(room));
        searched(|| (0..100).for_each(|_| tidy.push([PAINT; 24])));
        few("a list that grows");
        searched(|| drop(tidy));
        few("a list that is dropped");
        searched(|| (0..100).for_each(|_| plain.push([PAINT; 24])));
        assert!(LONGEST.take().0 >= 24, "a vector that grows");
        searched(|| drop(black_box(plain)));
        assert!(LONGEST.take().0 >= 2400, "a vector that is dropped");
    }
}

#[test]
fn parties_free_no_old_bytes_of_the_stack() {
    let mut group = Group::replayable(3, 5, "paint");
    let committee = group.committee.clone();
    loop {
        for node in &mut group.nodes {
            searched(|| node.signer.approve_key_generation(&committee.hash(), &committee.title())).unwrap();
        }
        let (session, task) = Session::key_generation(&committee).unwrap();
        let generated = carry(session, group.nodes.iter_mut().collect(), |_, node| node.signer.start(&task));
        few("key generation");
        match generated {
            Ok(_) => break,
            Err(error) => assert_eq!(error, Error::KeyRefused),
        }
    }
    let reports: Vec<_> =
        (1..).zip(&mut group.nodes).map(|(i, node)| (i, node.report.take().unwrap())).collect();
    let key = group.certify(&reports, None);
    let message = Message::new(b"test", b"text").unwrap();
    searched(|| group.approve(&key, &message));
    few("approvals");
    for packed in [false, true] {
        let (session, task) = match packed {
            false => Session::batch(&key, &[1, 2, 3, 4, 5], 8, &mut group.source).unwrap(),
            true => Session::packed(&key, &[1, 2, 3, 4, 5], 8, [2, 3], &mut group.source).unwrap(),
        };
        let nodes = group.nodes.iter_mut().collect();
        let mut batch = carry(session, nodes, |_, node| node.signer.start(&task)).unwrap();
        few("a batch");
        while batch.attempts_left() > 0 {
            let (session, opening) = batch.signing::<Vec<Signature>>(2, &message).unwrap();
            let nodes = group.nodes.iter_mut().take(batch.parties().len()).collect();
            carry(session, nodes, |_, node| node.signer.open_signing(node.batch.unwrap(), &opening)).unwrap();
            few("a signing session");
        }
        searched(|| group.drop_batch());
        few("the end of a batch");
    }
    let mut new = group.replayable_later(3, 4, "paint later");
    let (from, to) = (committee.hash(), &new.committee);
    let word = resharing_word(&to.title(), &from, &to.hash(), key.key_hash());
    for node in &mut group.nodes {
        searched(|| node.signer.approve_resharing(&key, &from, to, &word, 1)).unwrap();
    }
    for node in &mut new.nodes {
        searched(|| node.signer.approve_joining(&key, &from, to, &word, 1)).unwrap();
    }
    let (session, task) = Session::resharing(&key, &[1, 2, 3], to).unwrap();
    let nodes = group.nodes.iter_mut().take(3).chain(&mut new.nodes).collect();
    carry(session, nodes, |party, node| match party {
        Party::Old(_) => node.signer.start(&task),
        Party::New(_) => node.signer.join(&task),
    })
    .unwrap();
    few("a resharing");
    searched(|| drop((group.nodes, new.nodes)));
    few("the end of the processes");
}

const MARK: u8 = 0x3c;
/// More than the frames of the unwinding overwrite.
const MARKS: usize = 1 << 14;

/// A source that leaves marks in its frame, as it would leave its bytes, and says where. It may panic then.
fn marking(at: Arc<AtomicUsize>, panics: bool) -> support::Source {
    let mut inner = support::fixed("marks".into());
    Box::new(move |out| {
        let mut frame = [MARK; MARKS];
        at.store(black_box(&mut frame).as_ptr() as usize, Relaxed);
        assert!(!panics, "the source panics");
        inner(out);
    })
}

#[test]
fn a_panic_of_the_source_leaves_no_marks_on_the_stack() {
    let (mut group, mut meter) = (Group::replayable(3, 3, "panic"), Meter::new(3));
    let key = group.key(&mut meter);
    for panics in [false, true] {
        let at = Arc::default();
        group.restart(|_| marking(Arc::clone(&at), panics));
        let (_, task) = Session::batch(&key, &[1, 2, 3], 4, support::fresh()).unwrap();
        let started = catch_unwind(AssertUnwindSafe(|| group.nodes[0].signer.start(&task).unwrap()));
        let left = longest(at.load(Relaxed) as *const u8, MARKS, MARK);
        assert_eq!(started.is_err(), panics);
        assert!(left < 16, "{left} marks after a call that panics: {panics}");
    }
}

#[test]
fn the_short_clearing_also_follows_a_panic() {
    let at = Cell::new(0);
    let marks = || {
        let mut frame = [MARK; 3 << 10];
        at.set(black_box(&mut frame).as_ptr() as usize);
        std::panic::resume_unwind(Box::new(()));
    };
    assert!(catch_unwind(AssertUnwindSafe(|| secret::clearing_near(marks))).is_err());
    assert!(longest(at.get() as *const u8, 3 << 10, MARK) < 16);
}
