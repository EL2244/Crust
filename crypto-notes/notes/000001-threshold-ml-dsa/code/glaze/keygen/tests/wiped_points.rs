//! Round 3 of version 3 frees no block that holds the start of a point.
#![cfg(feature = "groups")]
#![allow(unsafe_code)]
use glaze_joined::form::Form;
use glaze_joined::keys::List;
use glaze_keygen::Alone;
use glaze_keygen::run::groups::{KeyGen, Next, Relay, describe};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static HEADS: RefCell<Vec<[u8; 16]>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that keeps the first bytes of each block that it frees. A block that grows moves. It reads bytes that
/// may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() >= 16 && ON.try_with(|on| on.replace(false)) == Ok(true) {
            let head = unsafe { block.cast::<[u8; 16]>().read() };
            let _ = HEADS.try_with(|heads| heads.borrow_mut().push(head));
            ON.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

#[test]
fn no_point_stays_in_a_freed_block() {
    let list = List::formed(Form::PLAIN, &[148], &[]).unwrap();
    let keys: Vec<_> = (1..11).map(|i| glaze_keygen::store::enrol(&[i; 64])).collect();
    let description = describe(&list, &keys).unwrap();
    let start = |i: usize| KeyGen::start(&[i as u8 + 1; 64], i, &description, 1, &[99; 64]).unwrap();
    let step = |(run, reply): (KeyGen, Vec<u8>)| match run.reply(&reply, &Alone) {
        Ok(Next::Send(run, out)) => (*run, out),
        _ => panic!("a round that passes"),
    };
    let (runs, sent): (Vec<_>, Vec<_>) = (0..10).map(start).unzip();
    let mut relay = Relay::new(&description).unwrap();
    let (mut runs, sent): (Vec<_>, Vec<_>) =
        runs.into_iter().zip(relay.round(&sent).unwrap()).map(step).unzip();
    let reply = relay.round(&sent).unwrap().swap_remove(0);
    ON.set(true);
    let (_run, out) = step((runs.swap_remove(0), reply));
    ON.set(false);
    let found = || HEADS.take().iter().filter(|head| out.windows(16).any(|w| w == &head[..])).count();
    assert!(out.len() > 7 * 640);
    assert_eq!(found(), 0);
    ON.set(true);
    drop(std::hint::black_box(out[64..].to_vec()));
    ON.set(false);
    assert_eq!(found(), 1, "the control");
}
