//! In the session of the demo, a signer's shares of the program go with the opening of toss 2, and its engine with the
//! last echo of the final check.
#![allow(unsafe_code)]
mod common;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use common::{crs, open, party};
use harness::seed::Seeds;
use moulin_mpc::engine::Lattice;
use moulin_mpc::session::Step;

/// The blocks that are followed: that of the engine's state, and all from this size on.
const ENGINE: usize = size_of::<Lattice>();
const LARGE: usize = 1 << 16;
/// The block of the program's shares: three vectors of slots, the constant 1 and the room for new values.
const SHARES: usize = 8 * (3 * 16_384 + 1 + 200_000);

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    /// The followed blocks that the party's calls took and that still live, with their sizes.
    static LIVE: [Cell<(usize, usize)>; 1024] = const { [const { Cell::new((0, 0)) }; 1024] };
}

fn note(old: usize, new: (usize, usize)) {
    let _ = LIVE.try_with(|live| live.iter().find(|place| place.get().0 == old).map(|place| place.set(new)));
}

struct Follow;

unsafe impl GlobalAlloc for Follow {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc(layout) };
        if (layout.size() == ENGINE || layout.size() >= LARGE) && ON.try_with(Cell::get) == Ok(true) {
            note(0, (block as usize, layout.size()));
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() == ENGINE || layout.size() >= LARGE {
            note(block as usize, (0, 0));
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static FOLLOW: Follow = Follow;

fn followed<T>(on: bool, call: impl FnOnce() -> T) -> T {
    ON.set(on);
    let out = call();
    ON.set(false);
    out
}

#[test]
fn shares_and_engine_go_at_their_rounds() {
    let (crs, (mut coordinator, task)) = (crs(2), open::<Lattice>(2));
    let start = |i| followed(i == 1, || party::<Lattice>(i, 2, &task, Seeds::Fixed("erased")).unwrap());
    let (mut parties, mut lives) = (Vec::from_iter((0..2).map(start)), Vec::new());
    // After each message has left: whether the shares, the engine and any large block live.
    loop {
        (0..2).for_each(|i| coordinator.take(i, &std::mem::take(&mut parties[i].1)).unwrap());
        let sizes = LIVE.with(|live| Vec::from_iter(live.iter().map(|place| place.get().1)));
        assert_eq!(sizes[sizes.len() - 1], 0, "the list has room");
        lives.push([sizes.contains(&SHARES), sizes.contains(&ENGINE), sizes.iter().any(|&x| x >= LARGE)]);
        let turn = coordinator.close(&crs).unwrap();
        if turn.done.is_some() {
            break;
        }
        for (i, (party, message)) in parties.iter_mut().enumerate() {
            let reply = turn.replies.to(i);
            match followed(i == 1, || party.round(&crs, &reply).unwrap()) {
                Step::Send(next) => *message = next,
                _ => panic!("a signer speaks in each round"),
            }
        }
    }
    // Round 1 is the upload, and rounds 5 to 9 are the final check.
    let rounds = |k: usize| Vec::from_iter((0..lives.len()).filter(|&r| lives[r][k]));
    assert_eq!(lives.len(), 10);
    assert_eq!([rounds(0), rounds(1), rounds(2)], [1..5, 1..9, 1..9].map(Vec::from_iter));
}
