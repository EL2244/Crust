//! A later read of freed memory. The variants let a buffer of secrets grow. The allocator moves each block that grows,
//! as the one in the tests of the crate does, and keeps what is freed. A system's allocator may grow a block in place.
#![allow(unsafe_code)]
#[path = "../../../graupel/core/tests/common/mod.rs"]
mod common;

use attacks_graupel::{forges, opening_from, report, s1_under};
use common::clear::{self, Clear};
use graupel::dealer::{Dealt, deal_with};
use graupel::key::{GroupKey, KeyShare};
use graupel::sharing::{self, SHARE_BYTES};
use graupel::table::Table;
use graupel::{coordinator, party};
use graupel_fhe::opening::DEGREE;
use harness::seed::fixed;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

const ROOM: usize = 4096;

thread_local! {
    static KEPT: Cell<Option<usize>> = const { Cell::new(None) };
    static BLOCKS: [Cell<(usize, usize)>; ROOM] = const { [const { Cell::new((0, 0)) }; ROOM] };
}

struct Keeping;

unsafe impl GlobalAlloc for Keeping {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        match KEPT.try_with(Cell::get) {
            Ok(Some(count)) => {
                BLOCKS.with(|blocks| blocks[count].set((block as usize, layout.size())));
                KEPT.set(Some(count + 1));
            }
            _ => unsafe { System.dealloc(block, layout) },
        }
    }
}

#[global_allocator]
static KEEPING: Keeping = Keeping;

/// The bytes of each block that this thread frees during the work.
fn freed(work: impl FnOnce()) -> Vec<&'static [u8]> {
    KEPT.set(Some(0));
    work();
    let count = KEPT.take().unwrap();
    let bytes = |(at, size): (usize, usize)| unsafe { std::slice::from_raw_parts(at as *const u8, size) };
    BLOCKS.with(|blocks| blocks[..count].iter().map(|b| bytes(b.get())).collect())
}

fn key(threshold: u8, parties: u8) -> (Dealt, Table<Clear>) {
    let mut clear = |s: &_, table: &mut Vec<u8>| table.extend_from_slice(&clear::part(s));
    let dealt = deal_with(threshold, parties, &fixed("freed", 0), &mut clear);
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    (dealt, table)
}

/// Party 1 loads its record, seals it again and erases all. The reader holds the share of party 3 and public values.
#[test]
fn a_share_after_its_erasure() {
    let (dealt, table) = key(2, 3);
    let (stored, head) = (dealt.shares[0].sealed(), dealt.group.encode());
    let blocks = freed(|| drop(KeyShare::unseal(&stored).unwrap().sealed()));
    let at = GroupKey::BYTES + 1;
    let words: Vec<u8> = dealt.shares[0].share()[..8].iter().flat_map(|x| x.to_le_bytes()).collect();
    let holds = |piece: &[u8]| blocks.iter().any(|b| b.windows(32).any(|w| w == piece));
    report("the start of the share in a freed block", holds(&stored[at..at + 32]) || holds(&words), "false");
    let whole = |b: &&[u8]| b.len() >= at + SHARE_BYTES && b.starts_with(&head);
    let share =
        blocks.into_iter().find(whole).and_then(|b| sharing::read(&b[at..at + SHARE_BYTES], DEGREE).ok());
    let opening = share.map(|s| opening_from(&[(1, &s), (3, dealt.shares[2].share())]));
    let forged = opening.is_some_and(|ok| forges(&dealt.group.public_key, &s1_under(&table, &ok)));
    report("forgery from a freed block and one corrupt share, at 2 of 3", forged, "false");
}

/// Party 1 starts a batch and drops it. The judge counts copies of its pair keys in freed blocks, and no key is taken.
#[test]
fn pair_keys_after_a_batch() {
    let (dealt, table) = key(2, 5);
    for signers in [&[1, 2, 3, 4][..], &[1, 2, 3, 4, 5]] {
        let task = coordinator::start(&dealt.group, 1, signers).unwrap().1;
        let blocks =
            freed(|| drop(party::start(&dealt.shares[0], &table, &task, &fixed("fresh", 0)).unwrap()));
        let found = |key: &&[u8]| blocks.iter().any(|b| b.windows(32).any(|w| w == *key));
        let count = dealt.shares[0].pair_keys().chunks(32).skip(1).filter(found).count();
        report(&format!("pair keys in freed blocks, {} signers", signers.len()), count, "0");
    }
}
