//! A pool wipes the list of its blocks, whose unset bytes can hold old bytes of the stack.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use glaze::session::Signer;
use glaze::{dealer, params};
use harness::Meter;
use harness::seed::Seeds;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::Arc;

/// Five blocks of 312 bytes.
const LIST: usize = 5 * 312;

thread_local! {
    /// The counts of freed lists that are zero and that are not.
    static FREED: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

/// An allocator that reads each freed block with the size of the list. It reads bytes that may be unset, which lies
/// outside the language's rules.
struct Count;

unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() == LIST {
            let wiped = unsafe { std::slice::from_raw_parts(block, LIST) }.iter().all(|x| *x == 0);
            let _ = FREED.try_with(|n| n.update(|(a, b)| (a + wiped as usize, b + !wiped as usize)));
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

fn freed<T>(value: T) -> (usize, usize) {
    FREED.set((0, 0));
    drop(std::hint::black_box(value));
    FREED.get()
}

#[test]
fn a_dropped_pool_frees_its_blocks_wiped() {
    let (row, seeds) = (params::Row { per_block: 3, ..params::row(8, 8).unwrap() }, Seeds::Fixed("blocks"));
    let deal = |s| dealer::any::deal_for(row, glaze_proof::Params::level192(), &seeds.get("deal", 0, s)).ok();
    let (group, keys) = (0..8).find_map(deal).unwrap();
    let mut signers: Vec<_> = keys.into_iter().map(|k| Signer::new(Arc::clone(&group), k)).collect();
    let (mut meter, set) = (Meter::new(8), (0..8).collect::<Vec<_>>());
    let pass = common::into_window;
    let pre = common::prepare_changed(&mut meter, &group, &mut signers, &set, 5, seeds, 0, &pass).unwrap();
    let _ = common::sign(&mut meter, &group, &mut signers, &set, &pre, &mut 0, b"m", seeds, 0);
    signers.iter_mut().for_each(|s| s.retire(4).unwrap());
    assert_eq!(freed(signers), (8, 0));
    // The control: a list that is not wiped is told from one that is.
    assert_eq!(freed((vec![0u8; LIST], vec![1u8; LIST])), (1, 1));
}
