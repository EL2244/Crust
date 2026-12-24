//! A signer has next to no room for old bytes of the stack, and its pool and coins are freed wiped.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use glaze::session::{self, Abort, Coins, Group, Key, Signer};
use glaze::{dealer, params};
use harness::seed::Seeds;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::hint::black_box;
use std::sync::Arc;

thread_local! {
    static WATCH: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that keeps a copy of each block that is freed under watch. It reads bytes that may be unset, which lies
/// outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if WATCH.try_with(|watch| watch.replace(false)) == Ok(true) {
            let copy = unsafe { std::slice::from_raw_parts(block, layout.size()) }.to_vec();
            FREED.with_borrow_mut(|freed| freed.push(copy));
            WATCH.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// The blocks that the drop of a value frees.
fn freed<T>(value: T) -> Vec<Vec<u8>> {
    WATCH.set(true);
    drop(black_box(value));
    WATCH.set(false);
    FREED.take()
}

/// Leaves marks in the frames that the next call takes.
#[inline(never)]
fn soil(mark: u8) {
    black_box(&mut [mark; 1 << 16]);
}

const SEEDS: Seeds = Seeds::Fixed("signers");

fn deal() -> (Arc<Group>, Vec<Key>) {
    let row = params::Row { per_block: 2, ..params::row(8, 8).unwrap() };
    let deal = |s| dealer::any::deal_for(row, glaze_proof::Params::level192(), &SEEDS.get("deal", 0, s)).ok();
    (0..8).find_map(deal).unwrap()
}

#[inline(never)]
fn boxed(group: &Arc<Group>, key: Key) -> Box<Signer> {
    Box::new(Signer::new(Arc::clone(group), key))
}

#[test]
fn a_new_signer_has_room_for_its_last_pool_id_alone() {
    // A word each for group, coins and pool, five for the last pool id, and one for the cheat of the feature lab.
    assert!(size_of::<Signer>() <= size_of::<Key>() + 64 + 8 * cfg!(feature = "lab") as usize);
    let (group, keys) = deal();
    let mut blocks = keys.into_iter().zip([0xa5, 0x5a]).map(|(key, mark)| {
        soil(mark);
        freed(boxed(&group, key)).into_iter().find(|b| b.len() == size_of::<Signer>()).unwrap()
    });
    let (one, two) = (blocks.next().unwrap(), blocks.next().unwrap());
    let marked = one.iter().zip(&two).filter(|x| *x == (&0xa5, &0x5a)).count();
    assert!(marked < 40, "{marked}");
}

/// Eight signers with coins, and the request of round 1.
fn with_coins() -> (Vec<Signer>, Vec<u8>) {
    let (group, keys) = deal();
    let (id, set) = ([9; 32], (0..8).collect::<Vec<_>>());
    let dealt = common::deal_coins(&SEEDS.get("coins", 0, 0), &group, 2);
    let mut signers: Vec<_> = keys.into_iter().map(|k| Signer::new(Arc::clone(&group), k)).collect();
    for (place, signer) in signers.iter_mut().enumerate() {
        signer.take_coins(dealt.coins(id, &set, place));
    }
    let numbers = [8].into_iter().chain(0..8).chain([1u16]);
    (signers, id.into_iter().chain(numbers.flat_map(u16::to_le_bytes)).collect())
}

/// The counts of blocks with the size of coins that are zero and that are not.
fn coins(blocks: Vec<Vec<u8>>) -> (usize, usize) {
    let (zero, other): (Vec<_>, Vec<_>) =
        blocks.iter().filter(|b| b.len() == size_of::<Coins>()).partition(|b| b.iter().all(|&x| x == 0));
    (zero.len(), other.len())
}

#[test]
fn coins_are_freed_wiped() {
    assert_eq!(coins(freed(with_coins().0)), (8, 0));
    let (mut signers, request) = with_coins();
    WATCH.set(true);
    let started = signers[0].pool_start(&request, &[1; 32]);
    assert_eq!(coins(freed(started)).0, 1);
    // The control: a block that is not wiped is told from one that is.
    assert_eq!(coins(freed((vec![0u8; size_of::<Coins>()], vec![1u8; size_of::<Coins>()]))), (1, 1));
}

type Step<'a> = &'a dyn Fn(usize, &mut Signer) -> Result<Vec<u8>, Abort>;

#[test]
fn a_freed_pool_keeps_no_part_of_its_salt() {
    let (mut signers, request) = with_coins();
    let mut round = |step: Step| -> Vec<Vec<u8>> {
        signers.iter_mut().enumerate().map(|(i, s)| step(i, s).unwrap()).collect()
    };
    let first = round(&|i, s| s.pool_start(&request, &SEEDS.get("pool", i, 0))).concat();
    let secrets = round(&|_, s| s.pool_echo(&first)).concat();
    let shares = round(&|_, s| s.pool_toss(&secrets));
    let links = session::sum_links(2, &shares.iter().map(|r| &r[..]).collect::<Vec<_>>()).unwrap();
    let checks = round(&|_, s| s.pool_link(&links)).concat();
    let commits = round(&|i, s| s.pool_check(&checks, &SEEDS.get("check", i, 0))).concat();
    let openings = round(&|_, s| s.pool_settle(&commits));
    let sought: Vec<&[u8]> = openings.iter().flat_map(|o| o[18..].windows(6)).collect();
    let found = |blocks: Vec<Vec<u8>>| blocks.iter().any(|b| b.windows(6).any(|w| sought.contains(&w)));
    assert!(!found(freed(signers)));
    // The control: a salt in a freed block is found.
    assert!(found(freed(openings[3][40..].to_vec())));
}
