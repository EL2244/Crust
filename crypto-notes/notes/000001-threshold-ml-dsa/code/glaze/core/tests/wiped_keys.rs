//! A key that moves leaves no kappa, inverse or phi in a freed block, and its box has clean padding.
#![allow(unsafe_code)]
use glaze::key::Tested;
use glaze::list::{self, List};
use glaze::session::{self, Key, Signer};
use glaze::{dealer, params};
use glaze_proof::Params;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::mem::offset_of;
use std::sync::Mutex;

static FREED: Mutex<Vec<Vec<u8>>> = Mutex::new(Vec::new());

thread_local! {
    static BUSY: Cell<bool> = const { Cell::new(false) };
}

/// An allocator that keeps a copy of each freed block of 32 bytes or more. A block that grows moves. It reads bytes that
/// may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() >= 32 && BUSY.try_with(|busy| busy.replace(true)) == Ok(false) {
            let copy = unsafe { std::slice::from_raw_parts(block, layout.size()) }.to_vec();
            FREED.lock().unwrap().push(copy);
            BUSY.set(false);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Four values of kappa, and two each of its inverse and of phi, as they lie in memory.
fn marks(t: &Tested) -> [Vec<u8>; 3] {
    let wide = |x: &[i128]| x.iter().flat_map(|v| v.to_ne_bytes()).collect();
    [t.kappa[..4].iter().flat_map(|v| v.to_ne_bytes()).collect(), wide(&t.inverse[..2]), wide(&t.phi[..2])]
}

/// The count of places in freed blocks that hold a mark, and of set bytes in the padding of tested rests. It empties
/// the record.
fn found(sought: &[Vec<u8>]) -> usize {
    BUSY.set(true);
    let freed = std::mem::take(&mut *FREED.lock().unwrap());
    let boxes = freed.iter().filter(|b| b.len() == size_of::<Tested>());
    let padded = boxes.flat_map(|b| &b[offset_of!(Tested, row) + 1..]).filter(|x| **x != 0).count();
    let hits = freed.iter().flat_map(|b| b.windows(32)).filter(|w| sought.iter().any(|s| s == w)).count();
    drop(freed);
    BUSY.set(false);
    hits + padded
}

/// Moves each key into a signer of its own, and gives the marks of all.
fn handed(group: &std::sync::Arc<session::Group>, keys: Vec<Key>) -> Vec<Vec<u8>> {
    let sought = keys.iter().flat_map(|k| marks(&k.tested)).collect();
    let mut signers = Vec::new();
    for key in keys {
        signers.push(Signer::new(group.clone(), key));
    }
    sought
}

#[test]
fn keys_that_move_leave_nothing() {
    let proof = Params::level192();
    let deal = |s| dealer::deal_for(params::row(8, 8).unwrap(), proof, &[s; 32]).ok();
    let (group, keys) = (0..8).find_map(deal).unwrap();
    let sought = handed(&group, keys);
    assert_eq!(found(&sought), 0, "dealt");
    let list = List::new(&list::row(17).unwrap(), &[17, 112], &[]).unwrap();
    let (public, mut entries) = dealer::deal_listed(&list, proof, &[7; 32]).unwrap();
    let name = session::key_name(&public);
    let group = dealer::group_listed(112, proof, public, None, None).unwrap();
    let mut keys = Vec::new();
    for entry in entries.remove(1) {
        keys.push(list::load(&name, &list, entry).unwrap());
    }
    let sought = handed(&group, keys);
    assert_eq!(found(&sought), 0, "loaded");
    // The control: a copy that is freed is found.
    drop(std::hint::black_box([&[0; 2048][..], &sought[1]].concat()));
    assert_eq!(found(&sought), 1);
    // A key is its fields, with three lists and two boxes, so a move copies no secret and no unset byte.
    assert_eq!(size_of::<Key>(), 2 * 8 + 3 * size_of::<Vec<u8>>() + 2 * size_of::<Box<u8>>() + 64);
    assert_eq!(offset_of!(Tested, row) + 8, size_of::<Tested>());
}
