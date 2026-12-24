//! No block of the heap that List, the key block or a proof frees holds an unsent digest of a leaf or of a node above
//! leaves, or a copy of the cap of a key block.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

use common::run;
use glaze_joined::form::Form;
use glaze_joined::relation::Block;
use glaze_joined::{blocks, coordinator, keyblock, pool, toss};
use glaze_proof::Fp;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that keeps a copy of each block that it frees, unless it is zero. A block that grows moves.
/// It reads bytes that may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(|on| on.replace(false)) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            if bytes.iter().any(|&b| b != 0) {
                let _ = FREED.try_with(|freed| freed.borrow_mut().push(bytes.to_vec()));
            }
            ON.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Runs work with the watch on.
fn watched<T>(work: impl FnOnce() -> T) -> T {
    ON.set(true);
    let out = work();
    ON.set(false);
    out
}

/// The count of freed blocks that hold the first 16 bytes of a digest.
fn left(digests: &[Vec<u8>]) -> usize {
    let holds = |block: &&Vec<u8>| digests.iter().any(|s| block.windows(16).any(|w| w == &s[..16]));
    FREED.take().iter().filter(holds).count()
}

/// The watch finds none of the digests, and it finds each of them in a control.
fn clean(digests: &[Vec<u8>], at: &str) {
    assert_eq!(left(digests), 0, "{at}");
    watched(|| drop(std::hint::black_box(digests.to_vec())));
    assert_eq!(left(digests), digests.len());
}

#[test]
fn a_tree_leaves_no_copy() {
    for (n, size) in [(8usize, 48), (9, 48), (17, 64), (33, 64)] {
        let bytes: Vec<u8> = (0..n * size).map(|i| (7 * i + i / size) as u8 | 1).collect();
        let leaves = blocks::shorts(size, &bytes).to_vec();
        let (mut level, mut all) = (leaves.clone(), Vec::new());
        level.resize(n.next_power_of_two(), [0; 64]);
        while level.len() > 1 {
            all.extend(level.iter().filter(|x| **x != [0; 64]).map(|x| x.to_vec()));
            level = level.chunks(2).map(|two| blocks::root_and_path(size, b"c", two, 0).0).collect();
        }
        assert_eq!(level[0], watched(|| blocks::root_and_path(size, b"c", &leaves, n - 1).0));
        clean(&all, "a tree");
        watched(|| drop(blocks::shorts(size, &bytes)));
        clean(&all, "digests");
    }
}

#[test]
fn a_key_block_leaves_no_cap() {
    let (group, keys) = run::small(5, 2, 1);
    let layout = group.follows.numbers.layout;
    let (context, size) = (toss::context(&[1; 64], 0, u32::MAX), layout.key.cap_bytes());
    // The cap in a row, and as digests of 64 bytes.
    let sizes = [size, size / layout.key.digest * 64];
    let block = Block { layout, context, seed: [2; 32], kappa: keys[0].kappa(), nu: [Fp::ONE; 4] };
    let seen = || FREED.take().iter().filter(|b| sizes.contains(&b.len())).count();
    watched(|| keyblock::commit(&block));
    assert_eq!(seen(), 0, "at the commitment");
    watched(|| keyblock::prove(&block, &[3; 64], &[[Fp::ONE; 128]; 4])).expect("a proof");
    assert_eq!(seen(), 0, "at the proof");
    watched(|| drop(std::hint::black_box(sizes.map(|size| vec![1u8; size]))));
    assert_eq!(seen(), 2);
}

#[test]
fn list_and_a_proof_leave_no_shut_leaf() {
    for form in [Form::PLAIN, Form::TOSSED] {
        let (group, keys) = run::small_in(form, 5, 6, 1);
        let deal = || pool::dealt(&group, &keys, 1, &[1; 32], &run::into_window(&group)).expect("a pool");
        let size = group.follows.numbers.layout.block.digest;
        let leaves: Vec<Vec<u8>> = deal().0[0].view().leaves[0].chunks(size).map(|x| x.to_vec()).collect();
        let (ready, public) = watched(deal);
        clean(&leaves, "at List");
        let mut desk = run::Desk {
            signers: run::signers(&group, keys, ready),
            group: group.clone(),
            pool: public.clone(),
        };
        let sums = desk.commit(0);
        let mut block = coordinator::Block::new(&group, &public, 0, &sums).expect("sums");
        let request = desk.reveal(&mut block, b"m");
        desk.score(&mut block, &request);
        let (request, first) = (block.prove_request(0), &mut desk.signers[0]);
        watched(
            || if form.tossed() { first.fix(&request, &[9; 32]) } else { first.prove(&request, &[9; 32]) },
        )
        .expect("a reply");
        // The path of leaf 0 shows leaf 1.
        clean(&leaves[2..], "at the proof");
    }
}
