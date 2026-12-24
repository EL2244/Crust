//! A leaf whose proof fails is wiped, since it never leaves.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use glaze::session::{Abort, FP_BYTES, Signer, in_window, sum_cells};
use glaze::{dealer, params};
use glaze_proof::Fp;
use harness::Meter;
use harness::seed::Seeds;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::Arc;

thread_local! {
    /// The first values of the leaf as they lie in memory, and the count of freed blocks that begin with them.
    static SOUGHT: Cell<([u64; 4], usize)> = const { Cell::new(([0; 4], 0)) };
}

/// An allocator that reads the start of each freed block. It reads bytes that may be unset, which lies outside the
/// language's rules.
struct Seek;

unsafe impl GlobalAlloc for Seek {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() >= 32 {
            let start = unsafe { block.cast::<[u64; 4]>().read_unaligned() };
            let _ = SOUGHT.try_with(|s| s.update(|(x, n)| (x, n + (x == start && x != [0; 4]) as usize)));
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEEK: Seek = Seek;

fn value(b: &[u8], i: usize) -> u64 {
    let mut a = [0u8; 8];
    a[..FP_BYTES].copy_from_slice(&b[i * FP_BYTES..(i + 1) * FP_BYTES]);
    u64::from_le_bytes(a)
}

/// Party 0's reply to Prove, and the freed copies of the leaf. A group with another B^2 / 2 spoils the proof alone.
fn proved(off: i64, leaf: [u64; 4]) -> (Result<Vec<u8>, Abort>, usize) {
    let (row, seeds) = (params::Row { per_block: 2, ..params::row(8, 8).unwrap() }, Seeds::Fixed("leaves"));
    let deal = |s| dealer::any::deal_for(row, glaze_proof::Params::level192(), &seeds.get("deal", 0, s)).ok();
    let (mut g, keys) = (0..8).find_map(deal).unwrap();
    Arc::get_mut(&mut g).unwrap().parts().derived.half_b2_units += off;
    let mut s: Vec<_> = keys.into_iter().map(|k| Signer::new(Arc::clone(&g), k)).collect();
    let (mut meter, set) = (Meter::new(8), (0..8).collect::<Vec<_>>());
    let pre =
        common::prepare_changed(&mut meter, &g, &mut s, &set, 1, seeds, 0, &common::into_window).unwrap();
    let head = [&pre.id[..], &[0, 0]].concat();
    let made: Vec<_> = s.iter_mut().map(|x| x.commit(&head, &[1; 32]).unwrap()).collect();
    let sums = sum_cells(&g, &made.iter().map(|r| &r[64..]).collect::<Vec<_>>()).unwrap();
    let cms: Vec<u8> = made.iter().flat_map(|r| r[..64].to_vec()).collect();
    let reveal = [&head[..], &1u32.to_le_bytes(), b"m", &cms, &sums].concat();
    let pads: Vec<u8> = s.iter_mut().flat_map(|x| x.reveal(&reveal, b"m").unwrap()).collect();
    let score = [&head[..], &pads].concat();
    let scores: Vec<_> = s.iter_mut().map(|x| x.score(&score, &[2; 32]).unwrap()).collect();
    let sent = |k| scores.iter().map(|r| Fp::new(value(r, k))).collect::<Vec<_>>();
    let k = (0..2).find(|&k| in_window(&g, &sent(k))).expect("a pass");
    let listed = scores.iter().flat_map(|r| r[k * FP_BYTES..(k + 1) * FP_BYTES].to_vec());
    let request: Vec<u8> = head.iter().copied().chain((k as u16).to_le_bytes()).chain(listed).collect();
    SOUGHT.set((leaf, 0));
    let reply = s[0].prove(&request);
    (reply, SOUGHT.replace(([0; 4], 0)).1)
}

#[test]
fn a_leaf_is_wiped_when_its_proof_fails() {
    // The reply holds the view, the four links and then the leaf.
    let reply = proved(0, [0; 4]).0.unwrap();
    let held = |x| unsafe { std::mem::transmute::<Fp, u64>(Fp::new(x)) };
    let leaf = std::array::from_fn(|i| held(value(&reply[72..], 4 + i)));
    assert_eq!(proved(1 << 35, leaf), (Err(Abort::Nobody), 0));
    // The control: the leaf that was sent is found.
    assert!(proved(0, leaf).1 > 0);
}
