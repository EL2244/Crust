//! A group on the heap holds next to nothing of what lay on the stack before it was formed.
#![allow(unsafe_code)]
use glaze::centred::{self, Passed};
use glaze::list::{self, List};
use glaze::nonce::Samplers;
use glaze::normal::Rounder;
use glaze::session::{Group, Key};
use glaze::steer::Table;
use glaze::{dealer, params};
use glaze_proof::Params;
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::{Arc, Mutex};

const FILE: &[u8] = include_bytes!("../../../../specs/reference/glaze-centred-reduced.bin");

/// A group with the two counts of its Arc.
const SHARED: usize = (2 * size_of::<usize>()).next_multiple_of(align_of::<Group>()) + size_of::<Group>();
static FREED: Mutex<[u8; SHARED]> = Mutex::new([0; SHARED]);

/// An allocator that keeps a copy of the last freed block with the size of a shared group. It reads bytes that may be
/// unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() == SHARED {
            FREED.lock().unwrap().copy_from_slice(unsafe { std::slice::from_raw_parts(block, SHARED) });
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Leaves marks in the frames that the next call takes.
#[inline(never)]
fn soil(mark: u8) {
    black_box(&mut [mark; 1 << 21]);
}

#[inline(never)]
fn freed<T>(make: &dyn Fn() -> T) {
    drop(black_box(make()));
}

/// The count of places at which the freed block holds the mark of its run, in two runs with other marks.
fn marked<T>(make: &dyn Fn(u8) -> T) -> usize {
    let blocks = [0xa5, 0x5a].map(|mark| {
        FREED.lock().unwrap().fill(0);
        soil(mark);
        freed(&|| make(mark));
        FREED.lock().unwrap().to_vec()
    });
    assert!(blocks[0].iter().any(|&b| b != 0), "a block was freed");
    blocks[0].iter().zip(&blocks[1]).filter(|x| *x == (&0xa5, &0x5a)).count()
}

/// The tables of a centred row lie in boxes, so in no build does their absence leave room in a group.
#[test]
fn absent_tables_take_no_room() {
    assert!(size_of::<Table>() < 256);
    assert!(size_of::<Samplers>() <= size_of::<gauss::Shape>() + size_of::<Rounder>() + 48);
}

#[test]
fn a_group_holds_few_old_bytes() {
    let work = || {
        let (row, proof) = (params::row(8, 8).unwrap(), Params::level192());
        let seed = (0..8).find(|&s| dealer::deal_for(row, proof, &[s; 32]).is_ok()).unwrap();
        let list = List::new(&list::row(17).unwrap(), &[17, 112], &[]).unwrap();
        let public = || dealer::deal_listed(&list, proof, &[7; 32]).unwrap().0;
        let makers: [&dyn Fn(u8) -> Arc<Group>; 5] = [
            &|_| dealer::deal_for(row, proof, &[seed; 32]).unwrap().0,
            &|mark| {
                let (group, keys) = dealer::deal_for(row, proof, &[seed; 32]).unwrap();
                let public = std::mem::replace(Arc::into_inner(group).unwrap().parts().public, public());
                let member = |k: &Key| {
                    let (share, rest, pairs) = (k.share.clone(), k.share.clone(), k.pairs.clone());
                    dealer::Member { id: k.id, share, rest, scale: 1, pairs }
                };
                let members = keys.iter().map(member).collect();
                soil(mark);
                dealer::assemble(row, proof, public, None, members).unwrap().0
            },
            &|mark| {
                let public = public();
                soil(mark);
                dealer::group_plain(row, proof, public, None).unwrap()
            },
            &|mark| {
                let public = public();
                soil(mark);
                dealer::group_listed(112, proof, public, None, None).unwrap()
            },
            &|mark| {
                let public = public();
                let passed = Passed { row: 17, bd: centred::digest(&public.rho, FILE), pd: [0; 64] };
                soil(mark);
                let tables = centred::install(&public, &list, 17, FILE, Some(passed)).unwrap();
                soil(mark);
                dealer::group_listed(17, Params::level192(), public, None, Some(tables)).unwrap()
            },
        ];
        for (i, make) in makers.into_iter().enumerate() {
            // The arguments bring their padding and the room of an absent u_0 from the caller.
            let found = marked(make);
            assert!(found < 40, "{i}: {found}");
        }
        // The control: marks in a freed block are found.
        assert_eq!(marked(&|mark| vec![mark; SHARED]), SHARED);
    };
    std::thread::Builder::new().stack_size(16 << 20).spawn(work).unwrap().join().unwrap();
}
