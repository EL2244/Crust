//! An allocator that watches the blocks of two sizes, and sessions that stop after any round. It needs no paint on the
//! stack, so it sees a block as the last round left it.
#![allow(unsafe_code, dead_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use moulin_unaided::{Abort, Coordinator, Party, Session, Step};

thread_local! {
    static SOUGHT: Cell<[Option<Layout>; 2]> = const { Cell::new([None; 2]) };
    /// The sought blocks that went with zeros alone, those that went with other bytes, and all bytes that went.
    static GONE: Cell<[usize; 3]> = const { Cell::new([0; 3]) };
}

fn sought(layout: Layout) -> bool {
    SOUGHT.try_with(Cell::get).is_ok_and(|sought| sought.contains(&Some(layout)))
}

/// The allocator. A sought block starts with no zero, so one that goes with zeros alone was overwritten whole.
struct Watch;

unsafe impl GlobalAlloc for Watch {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc(layout) };
        if sought(layout) && !block.is_null() {
            unsafe { block.write_bytes(0xa5, layout.size()) };
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Ok(mut gone) = GONE.try_with(Cell::get) {
            if sought(layout) {
                let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
                gone[bytes.iter().any(|&byte| byte != 0) as usize] += 1;
            }
            gone[2] += layout.size();
            GONE.set(gone);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static WATCH: Watch = Watch;

/// Runs a call, and counts the blocks for an A or a B that it freed: with zeros alone, and with other bytes.
pub fn gone<A, B, T>(call: impl FnOnce() -> T) -> (T, [usize; 2]) {
    SOUGHT.set([Some(Layout::new::<A>()), Some(Layout::new::<B>())]);
    GONE.set([0; 3]);
    let out = call();
    SOUGHT.set([None; 2]);
    (out, [GONE.get()[0], GONE.get()[1]])
}

/// The bytes of the heap that a value gives back when it is dropped.
pub fn freed<T>(value: T) -> usize {
    GONE.set([0; 3]);
    drop(value);
    GONE.get()[2]
}

/// A party's next message on a reply, and its last message.
pub type Seat<'a> = (Box<dyn FnMut(&[u8]) -> Result<Option<Vec<u8>>, Abort> + 'a>, Option<Vec<u8>>);

/// The message of a step.
pub fn message<T>(step: Step<T>) -> Option<Vec<u8>> {
    match step {
        Step::Send(message) | Step::Last(message) | Step::Store(_, message) => Some(message),
        Step::Listen | Step::Done(_) => None,
    }
}

/// A party that has started.
pub fn seat<'a, S: Session + 'a>(
    context: &'a S::Context,
    started: Result<(Party<S>, Vec<u8>), Abort>,
) -> Seat<'a> {
    let (mut party, first) = started.unwrap();
    (Box::new(move |reply| party.round(context, reply).map(message)), Some(first))
}

/// Carries a session through so many rounds at most, and tells whether it ended. Then every other party aborts on a
/// reply of one byte, and all are dropped.
pub fn carry<S: Session>(
    mut at: Coordinator<S>,
    context: &S::Context,
    mut seats: Vec<Seat>,
    rounds: usize,
) -> bool {
    for _ in 0..rounds {
        for place in at.owing() {
            at.take(place, &seats[place].1.take().unwrap()).unwrap();
        }
        let turn = at.close(context).unwrap();
        for &place in &turn.readers {
            seats[place].1 = seats[place].0(&turn.replies.to(place)).unwrap();
        }
        if turn.done.is_some() {
            return true;
        }
    }
    assert!(seats.iter_mut().step_by(2).all(|seat| seat.0(&[0]).is_err()));
    false
}

/// Stops a session after no round, after one and so on up to its end. Each time, all its parties free the blocks of
/// their states with zeros alone. It gives the count of rounds.
pub fn each_stop<A, B>(parties: usize, mut session: impl FnMut(usize) -> bool) -> usize {
    let mut rounds = 0;
    loop {
        let (ended, counts) = gone::<A, B, _>(|| session(rounds));
        assert_eq!(counts, [parties, 0], "after {rounds} rounds");
        if ended {
            return rounds;
        }
        rounds += 1;
    }
}
