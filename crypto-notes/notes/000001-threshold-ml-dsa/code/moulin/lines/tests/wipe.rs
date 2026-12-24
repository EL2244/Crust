//! What the states of batches hold in line, where a move leaves it behind with no wipe.
#![allow(unsafe_code)]
#[path = "../support/run.rs"]
mod run;

use std::sync::atomic::{AtomicUsize, Ordering};

use harness::Meter;
use harness::seed::Seeds;
use moulin_core::field::P;
use moulin_lines::host;
use moulin_lines::packed::{Packed, task};
use moulin_majority::Abort;
use moulin_majority::channel::Message;
use moulin_majority::committee::Task;
use moulin_majority::prepare::{Early, Outputs, Program};
use moulin_majority::suite::D;
use moulin_majority::wire::Landed;
use run::{SMALL, Small, Starts};

/// The count of elements of K that the bytes of the value itself can hold: runs of D words from 2^24 to P.
fn elements<T>(value: &T) -> usize {
    let at = (value as *const T).cast::<u64>();
    // SAFETY: each word lies inside the value, whose type is aligned to words.
    let words = Vec::from_iter((0..size_of::<T>() / 8).map(|i| unsafe { at.add(i).read_volatile() }));
    words.split(|&x| x < 1 << 24 || x >= P).map(|run| run.len() / D).sum()
}

static MOST: AtomicUsize = AtomicUsize::new(0);

/// The program, which notes the count after each step.
struct Counted(Packed<Small>);

impl Program for Counted {
    fn new(task: &Task) -> Self {
        Self(Packed::new(task))
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        let out = self.0.step(e, landed);
        MOST.fetch_max(elements(&self.0), Ordering::Relaxed);
        out
    }

    fn outputs(self) -> Outputs {
        self.0.outputs()
    }
}

impl Starts for Counted {}

/// The one element is the coin sigma, which is public. It also shows that the search finds an element.
#[test]
fn a_packed_batch_holds_its_coin_alone_in_line() {
    let (mut world, mut meter) = (run::majority::World::new(5, Seeds::Fixed("wipe")), Meter::new(5));
    let committee = world.committee(3, 0, 5);
    let on = world.keygen(&mut meter, &committee, 0).ok().unwrap();
    let inner = task(&on, &[1, 2, 3, 4, 5], &SMALL, 2, 3).unwrap();
    assert!(run::prepare_on::<Counted>(&mut world, &mut meter, &on, &SMALL, inner, 0).is_ok());
    assert_eq!(MOST.load(Ordering::Relaxed), 1);
}

/// An empty place in line takes along old bytes of the stack, so the host's types add a name and pointers alone.
const ADDED: usize = 64 + 2 * size_of::<usize>();

#[test]
fn a_ready_batch_of_a_host_lies_behind_a_pointer() {
    assert!(size_of::<host::Ready>() <= 2 * ADDED);
    assert_eq!(size_of::<Option<host::Held>>(), size_of::<usize>());
}

#[test]
fn a_running_batch_and_its_suite_lie_behind_pointers() {
    assert!(size_of::<host::Prepare<Packed<Small>>>() <= ADDED);
}
