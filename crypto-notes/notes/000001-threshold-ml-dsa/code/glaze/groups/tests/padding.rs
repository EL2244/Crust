//! What differs between three deals, in the blocks that one thread frees, is a public value. The search reads all bytes,
//! padding and unset parts too. It does not see a value that is equal in all three deals.
#![allow(unsafe_code)]
use glaze::draw::Draw;
use glaze_groups::class::Class;
use glaze_groups::deal::Deal;
use glaze_groups::rests;
use glaze_groups::store::Store;
use glaze_joined::keys::Key;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::hint::black_box;

/// Bytes of the arena, and of the log behind it.
const ROOM: usize = 1 << 29;

/// The arena of a thread. Each deal starts it anew, so that the blocks of all deals have the same addresses.
struct Arena {
    base: Cell<usize>,
    on: Cell<bool>,
    /// The bytes in use in arena and log.
    used: [Cell<usize>; 2],
    /// The first free block of each size 2^k.
    free: [Cell<usize>; 32],
    /// The count of freed blocks, while the watch is on.
    count: Cell<Option<usize>>,
}

thread_local! {
    static ARENA: Arena = const {
        let (used, free) = ([const { Cell::new(0) }; 2], [const { Cell::new(0) }; 32]);
        Arena { base: Cell::new(0), on: Cell::new(false), used, free, count: Cell::new(None) }
    };
}

fn kind(layout: Layout) -> usize {
    layout.size().max(layout.align()).max(8).next_power_of_two().trailing_zeros() as usize
}

/// An allocator that logs each freed block that is not zero, behind its number and length. It reads bytes that may be
/// unset, which lies outside the language's rules.
struct Keep;

// SAFETY: a block of the arena is aligned to its size or to a page, lies inside the arena, serves one owner at a time
// and stays on its thread. All other calls go to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ARENA.with(|a| {
            if !a.on.get() {
                return unsafe { System.alloc_zeroed(layout) };
            }
            let (k, mut block) = (kind(layout), a.free[kind(layout)].get());
            if block != 0 {
                a.free[k].set(unsafe { *(block as *const usize) });
            } else {
                let at = a.used[0].get().next_multiple_of(1 << k.min(12));
                assert!(at + (1 << k) <= ROOM && layout.align() <= 4096);
                a.used[0].set(at + (1 << k));
                block = a.base.get() + at;
            }
            unsafe { (block as *mut u8).write_bytes(0, layout.size()) };
            block as *mut u8
        })
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        ARENA.with(|a| {
            let (len, from) = (layout.size(), a.used[1].get());
            if let Some(at) = a.count.get() {
                if unsafe { std::slice::from_raw_parts(block, len) }.iter().any(|&b| b != 0) {
                    a.used[1].set(from + 16 + len.next_multiple_of(8));
                    assert!(a.used[1].get() <= ROOM);
                    let to = (a.base.get() + ROOM + from) as *mut [usize; 2];
                    unsafe { to.write([at, len]) };
                    unsafe { block.copy_to_nonoverlapping(to.add(1).cast(), len) };
                }
                a.count.set(Some(at + 1));
            }
            if (block as usize).wrapping_sub(a.base.get()) >= ROOM || a.base.get() == 0 {
                return unsafe { System.dealloc(block, layout) };
            }
            unsafe { block.cast::<usize>().write(a.free[kind(layout)].replace(block as usize)) };
        })
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// A deal in the arena, on a stack that is wiped, since values take old bytes into their padding.
fn watched(x: u8) -> Life {
    ARENA.with(|a| {
        if a.base.get() == 0 {
            // SAFETY: the size is not zero, and the block is never freed.
            a.base.set(unsafe { System.alloc(Layout::from_size_align(2 * ROOM, 4096).unwrap()) } as usize);
        }
        assert!(a.base.get() != 0);
        a.used.iter().chain(&a.free).for_each(|x| x.set(0));
        ct::wiping::<{ 1 << 21 }, _>(|| ());
        a.on.set(true);
        let inside = life(x);
        a.on.set(false);
        let (mut out, mut from) = (inside.clone(), 0);
        std::mem::forget(inside);
        while from < a.used[1].get() {
            let head = (a.base.get() + ROOM + from) as *const [usize; 2];
            // SAFETY: dealloc wrote these two words and these bytes.
            let [at, len] = unsafe { head.read() };
            out.freed.insert(at, unsafe { std::slice::from_raw_parts(head.add(1).cast(), len) }.to_vec());
            from += 16 + len.next_multiple_of(8);
        }
        out
    })
}

const SET: [usize; 7] = [0, 1, 2, 3, 4, 5, 6];

/// The blocks that deal, check, load and key free, and the public values of the deal.
#[derive(Clone)]
struct Life {
    freed: BTreeMap<usize, Vec<u8>>,
    /// The record, the public key, and t in the forms in which blocks hold it.
    strings: Vec<Vec<u8>>,
    /// sid, the salt and g.
    names: Vec<u8>,
    /// The number of the first block of the control.
    control: usize,
}

/// The strings and names of a store.
fn public(store: &Store) -> (Vec<Vec<u8>>, Vec<u8>) {
    ct::wiped!(1 << 18, {
        let (record, public) = (store.record().bytes().to_vec(), store.record().public());
        let form = |each, f: fn(i64, i64) -> i64| {
            let t = public.t1.as_flattened().iter().zip(public.t0.as_flattened());
            Vec::from_iter(t.flat_map(|(&a, &b)| f(a as i64, b).to_le_bytes().into_iter().take(each)))
        };
        let names = [&record[138..266], &store.group()].concat();
        let mut strings = vec![form(4, |a, b| (a << 13) + b), form(4, |a, b| (a << 13) + 4096 - b)];
        strings.extend([form(4, |a, _| a), form(8, |a, _| a), form(8, |_, b| b), public.pk.clone(), record]);
        (strings, names)
    })
}

/// Four blocks, each with one byte of a secret behind fixed bytes.
fn control(fresh: &[u8; 64], key: &Key) -> Vec<Vec<u8>> {
    ct::wiped!(1 << 12, {
        let bytes =
            [fresh[9], key.share[3][9] as u8, key.tested.rest.x[0][0] as u8, key.tested.kappa[1] as u8];
        let block =
            |at: usize| Vec::from_iter((0..2 * at + 2).map(|x| if x > 2 * at { bytes[at] } else { 7 }));
        Vec::from_iter((0..4).map(block))
    })
}

#[inline(never)]
fn life(x: u8) -> Life {
    let count = |to| ARENA.with(|a| a.count.replace(to));
    let class = Class::of(&glaze_joined::keys::List::new(&[148], &[127]).unwrap()).unwrap();
    let mut fresh = [0u8; 64];
    Draw::new("glaze-groups/test-padding", &[&[x]]).fill(&mut fresh);
    count(Some(0));
    let deal = Deal::new(&class, &[5; 64], &fresh).unwrap();
    let passes = SET.map(|i| deal.table(i).unwrap().check(rests::Job::Set(127)).unwrap());
    let made = deal.finish(&passes).unwrap();
    let loaded = Box::new(Store::read(made[2].record(), 2, &made[2].write()).unwrap());
    let drawn = black_box(Box::new(loaded.drawn().unwrap()));
    let key = black_box(Box::new(drawn.key(148, &SET).unwrap()));
    let paused = count(None);
    let ((strings, names), mut left) = (public(&loaded), control(&fresh, &key));
    count(paused);
    drop(key);
    drop(drawn);
    drop((loaded, made));
    left.clear();
    Life { freed: BTreeMap::new(), strings, names, control: count(None).unwrap() - 4 }
}

impl Life {
    /// A block with a mark for each whole name, or None if it is the start of a public string with zeros behind.
    fn odd(&self, at: usize) -> Option<Vec<u8>> {
        let mut block = self.freed.get(&at).cloned().unwrap_or_default();
        let end = block.iter().rposition(|&b| b != 0).map_or(0, |x| x + 1);
        if end > 0 && self.strings.iter().any(|s| s.starts_with(&block[..end])) {
            return None;
        }
        for p in (0..(block.len() + 1).saturating_sub(64)).step_by(8) {
            if let Some(k) = self.names.chunks(64).position(|n| *n == block[p..p + 64]) {
                block[p..p + 64].fill(k as u8 + 1);
            }
        }
        Some(block)
    }
}

#[test]
fn three_deals_free_no_secret() {
    let run = || [1, 2, 3].map(watched);
    let [a, b, c] = std::thread::Builder::new().stack_size(1 << 23).spawn(run).unwrap().join().unwrap();
    assert!(a.control == b.control && a.control == c.control);
    let blocks = BTreeSet::from_iter([&a, &b, &c].iter().flat_map(|x| x.freed.keys().copied()));
    let same = |at: &usize| a.freed.get(at) == b.freed.get(at) && a.freed.get(at) == c.freed.get(at);
    let differs = |at: &usize| !same(at) && (a.odd(*at) != b.odd(*at) || a.odd(*at) != c.odd(*at));
    assert_eq!(Vec::from_iter(blocks.into_iter().filter(differs)), Vec::from_iter(a.control..a.control + 4));
}
