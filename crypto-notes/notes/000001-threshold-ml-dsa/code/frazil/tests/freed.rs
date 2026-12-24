//! A party that is dropped frees no word of the keys of an attempt or of its share, at any offset, also in the padding of what it holds.
#![cfg(feature = "lab")]
#![allow(unsafe_code)]
mod common;

use common::World;
use frazil::key::{GROUP_BYTES, Share};
use frazil::profile::{Form, Profile};
use frazil::view::Name;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering::SeqCst};

static SOUGHT: [AtomicU32; 64] = [const { AtomicU32::new(0) }; 64];
static COUNT: AtomicUsize = AtomicUsize::new(0);
static FOUND: AtomicUsize = AtomicUsize::new(0);

/// It counts the sought words in freed blocks.
struct Seeking;
unsafe impl GlobalAlloc for Seeking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        let sought = &SOUGHT[..COUNT.load(SeqCst)];
        for w in unsafe { std::slice::from_raw_parts(at, layout.size()) }
            .windows(4)
            .take_while(|_| !sought.is_empty())
        {
            let word = u32::from_le_bytes([w[0], w[1], w[2], w[3]]);
            FOUND.fetch_add(sought.iter().any(|x| x.load(SeqCst) == word) as usize, SeqCst);
        }
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static HEAP: Seeking = Seeking;

/// How many words of these bytes the blocks of a value hold when it is dropped.
fn freed<T>(bytes: &[u8], value: T) -> usize {
    for (w, to) in bytes.as_chunks().0.iter().zip(&SOUGHT) {
        to.store(u32::from_le_bytes(*w), SeqCst);
    }
    FOUND.store(0, SeqCst);
    COUNT.store(bytes.len() / 4, SeqCst);
    drop(std::hint::black_box(value));
    COUNT.store(0, SeqCst);
    FOUND.load(SeqCst)
}

/// One test, since both parts set the sought words.
#[test]
fn dropped_values_free_no_secret() {
    a_dropped_party_frees_no_word_of_its_keys();
    a_dropped_share_frees_no_word_of_its_parts();
}

fn a_dropped_party_frees_no_word_of_its_keys() {
    let p = Profile::row(Form::Two, 3, 4, 1).unwrap();
    let mut w = World::dealt(&p, Long::Aes, Seeds::Run(1)).small(2);
    w.short = true;
    w.fill(&mut Meter::new(p.n)).unwrap();
    let batch = w.coordinator.draw(0).batch;
    for x in w.parties.drain(..) {
        let keys = [0, 1].map(|index| x.attempt(&Name { batch, index }).unwrap().4);
        let keys = keys.as_flattened().as_flattened();
        assert_eq!((x.held()[0], freed(keys, keys[203..208].to_vec()), freed(keys, x)), (2, 1, 0));
    }
}

/// Short words may meet a public value of the group by chance.
fn a_dropped_share_frees_no_word_of_its_parts() {
    let p = Profile::row(Form::Three, 3, 4, 1).unwrap();
    let w = World::dealt(&p, Long::Aes, Seeds::Run(2));
    let stored = w.parties[0].secrets().0.encode();
    let (rest, again) = (&stored[GROUP_BYTES + 1..], || Share::decode(&stored).unwrap());
    let (first, ring, gamma) = w.parties[0].secrets().0.points();
    let words = |x: &[u64]| x[..32].iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>();
    let lane: Vec<_> = first[0][..64].iter().flat_map(|v| v.to_le_bytes()).collect();
    let low = |x: Vec<u8>| x.chunks(8).flat_map(|w| w[..4].to_vec()).collect::<Vec<_>>();
    for part in [rest[..32].to_vec(), rest[32..96].to_vec(), lane, low(words(&ring[0])), low(words(gamma))] {
        assert!(freed(&part, part.clone()) >= 8 && freed(&part, again()) < 4);
    }
}
