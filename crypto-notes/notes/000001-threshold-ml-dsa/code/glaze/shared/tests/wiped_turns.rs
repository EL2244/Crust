//! A dropped key frees no kappa, inverse or phi of a turn, and no turn has an unset byte.
#![allow(unsafe_code)]
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod keys;

use pingo::key::{Key, Turn};
use pingo::params::row;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that keeps a copy of each block that it frees. It reads bytes that may be unset, which lies outside
/// the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(|on| on.replace(false)) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            let _ = FREED.try_with(|freed| freed.borrow_mut().push(bytes.to_vec()));
            ON.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// The count of blocks that the drop of a value frees with a secret in them.
fn left<T>(value: T, secrets: &[Vec<u8>]) -> usize {
    ON.set(true);
    drop(std::hint::black_box(value));
    ON.set(false);
    let holds = |block: &&Vec<u8>| secrets.iter().any(|s| block.windows(s.len()).any(|w| w == &s[..]));
    FREED.take().iter().filter(holds).count()
}

#[test]
fn a_dropped_key_frees_no_shape() {
    let (row, set) = (row(5, 7, 3).unwrap(), [0, 1, 2, 4, 5]);
    let dealt = keys::pieces(&row, &[], &[2; 64]).unwrap();
    for party in set {
        let key = dealt.store(party).key(&set).unwrap();
        assert_eq!(key.turns.iter().flatten().count(), 3);
        let mut secrets = Vec::new();
        for shape in key.turns.iter().flatten().map(|t| &t.shape) {
            secrets.push(shape.kappa[1..5].iter().flat_map(|x| x.to_ne_bytes()).collect::<Vec<_>>());
            secrets.extend([shape.inverse, shape.phi].map(|x| [x[1], x[2]].map(i128::to_ne_bytes).concat()));
        }
        assert_eq!(left(key, &secrets), 0, "party {party}");
        assert_eq!(left(secrets.clone(), &secrets), 9, "the control");
    }
}

/// What an unset byte holds depends on the build, and their count does not. A key holds one pointer for a turn, which
/// is null for an empty one, and a turn holds two pointers and two lengths.
#[test]
fn no_turn_has_an_unset_byte() {
    let key =
        keys::pieces(&row(5, 7, 3).unwrap(), &[], &[2; 64]).unwrap().store(0).key(&[0, 1, 2, 4, 5]).unwrap();
    assert_eq!(size_of_val(&key.turns[..]), 5 * size_of::<usize>());
    assert_eq!(size_of::<Turn>(), 4 * size_of::<usize>());
}

/// A key from dealt parts takes a new list, and wipes the dealer's, in which an empty turn has unset bytes.
#[test]
fn a_dealt_key_wipes_the_list_of_the_dealer() {
    let (dealt, set) = (keys::pieces(&row(5, 7, 3).unwrap(), &[], &[2; 64]).unwrap(), [0, 1, 2, 4, 5]);
    let seeds = dealt.store(0).group_seeds(&set).unwrap();
    let turn = || Turn::dealt(&dealt.group, &[[0; 256]; 11], &[[0; 256]; 11]).ok();
    let list: Vec<Option<Turn>> = (0..5).map(|_| turn()).collect();
    let bytes = list.capacity() * size_of::<Option<Turn>>();
    ON.set(true);
    let key = Key::dealt(dealt.group.clone(), &set, 0, seeds, list);
    ON.set(false);
    let freed: Vec<_> = FREED.take().into_iter().filter(|block| block.len() == bytes).collect();
    assert_eq!((freed, key.turns.capacity()), (vec![vec![0; bytes]], 5));
}
