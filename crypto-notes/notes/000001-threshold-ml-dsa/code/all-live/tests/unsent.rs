//! A seed that a refused Reveal does not send is in no freed heap block.
#![allow(unsafe_code)]
use all_live::{Abort, Group, Pieces, Row, Session, Signer};
use harness::seed::fixed;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering::SeqCst};

static SOUGHT: [AtomicU8; 16] = [const { AtomicU8::new(0) }; 16];
static FOUND: AtomicUsize = AtomicUsize::new(0);
static ON: AtomicUsize = AtomicUsize::new(0);

struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        if ON.load(SeqCst) == 1 {
            let sought: [u8; 16] = core::array::from_fn(|i| SOUGHT[i].load(SeqCst));
            let block = unsafe { std::slice::from_raw_parts(p, layout.size()) };
            FOUND.fetch_add(block.windows(16).filter(|w| *w == sought).count(), SeqCst);
        }
        unsafe { System.dealloc(p, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

fn found(run: impl FnOnce()) -> usize {
    FOUND.store(0, SeqCst);
    ON.store(1, SeqCst);
    run();
    ON.store(0, SeqCst);
    FOUND.load(SeqCst)
}

#[test]
fn a_refused_reveal_leaves_no_seed() {
    let seeds: Vec<[u8; 64]> = (0..5).map(|i| fixed("party", i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(all_live::enrol).collect();
    let (record, parcels) =
        all_live::deal(&Row::find(Pieces::Stock, 3, 5).unwrap(), &keys, &fixed("dealer", 0)).unwrap();
    let g = Group::read(&record).unwrap();
    let load = |i: usize| Signer::load(&seeds[i], i as u16 + 1, &record, &parcels[i]).unwrap();
    let parties: Vec<Signer> = (0..5).map(load).collect();
    // Equal fresh bytes give an equal state, so the test knows the seed.
    let commit = |i: usize| parties[i].commit(&[1; 32], &fixed("fresh", i as u64)).unwrap();
    let values: Vec<Vec<u8>> = (0..5).map(|i| commit(i).1).collect();
    let request = Session::committed(&g, &[1; 32], &values).unwrap().reveal(&g, b"", b"m").unwrap();
    let sent = parties[0].reveal(commit(0).0, &request, b"", b"m").unwrap().1;
    (0..16).for_each(|i| SOUGHT[i].store(sent[64 + i], SeqCst));
    let state = commit(0).0;
    let refused = || assert_eq!(parties[0].reveal(state, &request, b"", b"n").err(), Some(Abort::Refused));
    assert_eq!(found(refused), 0);
    assert_eq!(found(|| drop(sent)), 1, "the control");
}
