//! What the freed boxes of a run and of a store, and the freed rows of a class, keep of the secrets that lay on the stack
//! when they were formed or moved.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use glaze_keygen::{Abort, Alone, lab, run, store};
use harness::seed::Seeds;
use mldsa::keccak::Xof;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// Bytes of the room from which a play takes its blocks.
const ROOM: usize = 1 << 27;

/// The start of the room, which one thread uses.
static START: AtomicUsize = AtomicUsize::new(0);

/// The state of the room: its first unused byte, the count of blocks in use, and for each power of two the
/// last freed block, which holds the address of the one before.
#[derive(Clone, Copy)]
struct Room {
    next: usize,
    used: usize,
    free: [usize; 32],
}

thread_local! {
    /// Whether blocks come from the room.
    static INSIDE: Cell<bool> = const { Cell::new(false) };
    static STATE: Cell<Room> = const { Cell::new(Room { next: 0, used: 0, free: [0; 32] }) };
    /// The sizes of the blocks to keep, or 0, and the count of kept blocks of the first size.
    static SIZES: Cell<[usize; 5]> = const { Cell::new([0; 5]) };
    static BOXES: Cell<usize> = const { Cell::new(0) };
    static FREED: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that gives two plays the same addresses, and keeps a copy of each freed block of some sizes. It reads
/// bytes that may be unset, which lies outside the language's rules.
struct Keep;

// SAFETY: a block of the room lies inside it at a multiple of 64, and serves again only after it was freed. Other calls
// go to the system's allocator with the same arguments. A block is read while it is live.
unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if INSIDE.try_with(Cell::get) != Ok(true) {
            return unsafe { System.alloc_zeroed(layout) };
        }
        let (mut room, size) = (STATE.get(), layout.size().max(64).next_power_of_two());
        let class = size.trailing_zeros() as usize;
        if layout.align() > 64 || room.next + size > START.load(Relaxed) + ROOM {
            return std::ptr::null_mut();
        }
        let block = if room.free[class] == 0 { room.next } else { room.free[class] } as *mut u8;
        if room.free[class] == 0 {
            room.next += size;
        } else {
            room.free[class] = unsafe { block.cast::<usize>().read() };
        }
        room.used += 1;
        STATE.set(room);
        unsafe { block.write_bytes(0, layout.size()) };
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if SIZES.try_with(|sizes| sizes.get().contains(&layout.size())) == Ok(true) {
            let (sizes, inside) = (SIZES.take(), INSIDE.take());
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            FREED.with_borrow_mut(|freed| freed.extend_from_slice(bytes));
            BOXES.set(BOXES.get() + usize::from(layout.size() == sizes[0]));
            SIZES.set(sizes);
            INSIDE.set(inside);
        }
        let (at, start) = (block as usize, START.load(Relaxed));
        if start == 0 || !(start..start + ROOM).contains(&at) {
            return unsafe { System.dealloc(block, layout) };
        }
        // After a panic another thread can free a block of the room, which then stays unused.
        if let Some(mut room) = STATE.try_with(Cell::get).ok().filter(|room| at < room.next) {
            let class = layout.size().max(64).next_power_of_two().trailing_zeros() as usize;
            unsafe { block.cast::<usize>().write(room.free[class]) };
            (room.free[class], room.used) = (at, room.used - 1);
            STATE.set(room);
        }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Runs a play in an empty room, and checks that it leaves none of its blocks there.
fn inside<T: Clone>(play: impl FnOnce() -> T) -> T {
    if START.load(Relaxed) == 0 {
        // SAFETY: the size is not zero. The block is never freed.
        START.store(unsafe { System.alloc(Layout::from_size_align(ROOM, 64).unwrap()) } as usize, Relaxed);
    }
    assert!(START.load(Relaxed) != 0);
    STATE.set(Room { next: START.load(Relaxed), used: 0, free: [0; 32] });
    INSIDE.set(true);
    let made = play();
    INSIDE.set(false);
    let copy = made.clone();
    drop(made);
    assert_eq!(STATE.get().used, 0);
    copy
}

/// Keeps the freed blocks of this size and the lists of rows, or none at the size 0. It first clears the stack below, so
/// that old bytes come from the next call alone.
#[inline(never)]
fn watch(size: usize) {
    black_box(&mut [0u8; 1 << 19]);
    let rows = [size_of::<glaze::params::Row>(), size_of::<glaze_joined::rows::Row>()];
    SIZES.set(if size == 0 { [0; 5] } else { [size, rows[0], 4 * rows[0], rows[1], 4 * rows[1]] });
}

type Key = [u8; 64];

const SEEDS: Seeds = Seeds::Fixed("padding");

/// The freed blocks, and the public names of the run.
type Left = (Vec<u8>, Vec<Vec<u8>>);

/// The places of the words in which the blocks of two plays differ, apart from public names and their pieces. The plays
/// differ in all secrets. A value that follows from a secret escapes if it is equal in both plays or equals a piece of a
/// name in both, which has a chance of about 1 in 30 for one uniform byte and 1 in 10 for one short coefficient.
fn found(a: &Left, b: &Left) -> Vec<usize> {
    let blank = |(blocks, names): &Left| {
        let mut blocks = blocks.clone();
        for at in 0..blocks.len() {
            if let Some(name) = names.iter().find(|name| blocks[at..].starts_with(name)) {
                blocks[at..at + name.len()].fill(0);
            }
        }
        blocks
    };
    let (x, y, names) = (blank(a), blank(b), [a.1.concat(), b.1.concat()]);
    let piece = |x: &[u8], y: &[u8]| {
        let differ = Vec::from_iter((0..8).filter(|&at| x[at] != y[at]));
        let (x, y) = (&x[differ[0]..=differ[differ.len() - 1]], &y[differ[0]..=differ[differ.len() - 1]]);
        names[0].windows(x.len()).zip(names[1].windows(x.len())).any(|pair| pair == (x, y))
    };
    assert!(x.len() == y.len() && !x.is_empty());
    let words = x.chunks(8).zip(y.chunks(8)).enumerate();
    words.filter(|(_, (x, y))| x != y && !piece(x, y)).map(|word| 8 * word.0).collect()
}

/// The description, the record, the string of party 1 and the certificate.
type Strings = [Vec<u8>; 4];

/// Plays a run, and keeps what party 1 frees: the box of its run after the start and after each step, and the rows of a
/// class in each call and in what follows the run.
macro_rules! play {
    ($version:path, $n:expr, $x:expr, $describe:expr, $start:expr, $relay:expr, $then:expr) => {{
        use $version::{KeyGen, Next};
        let own: Vec<Key> = (0..$n).map(|i| SEEDS.get("party", i, $x * (i == 1) as u64)).collect();
        let fresh: Vec<Key> = (0..$n).map(|i| SEEDS.get("run", i, $x)).collect();
        let description: Vec<u8> = $describe(&own.iter().map(store::enrol).collect::<Vec<_>>());
        let watched = |i: usize| watch(if i == 1 { size_of::<KeyGen>() } else { 0 });
        let start = |i: usize| {
            watched(i);
            let (run, out): (KeyGen, Vec<u8>) = $start(&own[i], i, &description, &fresh[i]).expect("a start");
            let run = *black_box(Box::new(run));
            watched(0);
            (run, out)
        };
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..$n).map(start).unzip();
        let (mut relay, mut names) = ($relay(&description).expect("a relay"), Vec::new());
        for _ in 0..3 {
            names.push(Vec::from_iter(sent.iter().map(|m| m[..64].to_vec())));
            let replies = relay.round(&sent).expect("replies");
            let step = |(i, run): (usize, KeyGen)| {
                watched(i);
                let Ok(Next::Send(run, out)) = run.reply(&replies[i], &Alone) else {
                    panic!("a round that passes")
                };
                let run = *black_box(run);
                watched(0);
                (run, out)
            };
            (runs, sent) = runs.into_iter().enumerate().map(step).unzip();
        }
        let replies = relay.round(&sent).expect("replies");
        let last = |(i, run): (usize, KeyGen)| {
            watched(i);
            let Ok(Next::Certify { stored, message, .. }) = run.reply(&replies[i], &Alone) else {
                panic!("a round that passes")
            };
            watched(0);
            (stored, message)
        };
        let (stored, sent): (Vec<_>, Vec<_>) = runs.into_iter().enumerate().map(last).unzip();
        assert!(BOXES.take() == 4 && FREED.with_borrow(Vec::len) > 4 * size_of::<KeyGen>(), "four boxes, and rows");
        let (record, certificate) = (relay.record().expect("a record"), relay.round(&sent).expect("replies"));
        // Round 2 sends the coins, which are secret until they leave. A record begins with did, sid, lst, salt and rho.
        names[1] = record[..288].chunks(64).map(<[u8]>::to_vec).collect();
        let strings: Strings = [description, record, stored[1].to_vec(), certificate[1].clone()];
        watch(usize::MAX);
        $then(&strings);
        watch(0);
        ((FREED.take(), names.concat()), strings)
    }};
}

type Load = fn(&[u8], (&Key, usize), &[u8], &[u8]) -> Result<store::Store, Abort>;

fn loaded(load: Load, [description, record, stored, certificate]: &Strings) -> store::Store {
    load(description, (&store::kid(record), 1), stored, certificate).expect("a store")
}

/// What party 1 frees in a load and with the box of its store, on its string with the secrets under a mask and a tag
/// that fits them.
fn masked(load: Load, strings: &Strings, mask: u8) -> Left {
    let mut strings = strings.clone();
    let (kid, from, to) = (store::kid(&strings[1]), 2 + strings[1].len(), strings[2].len() - 32);
    let mut stream = Xof::labelled(b"mask").with(&[mask]).finish();
    strings[2][from..to].iter_mut().for_each(|x| *x ^= stream.byte());
    let tag =
        Xof::labelled(b"glaze/key-store").with(&kid).with(&[1, 0]).with(&strings[2][from..to]).digest32();
    strings[2][to..].copy_from_slice(&tag);
    watch(size_of::<store::Store>());
    drop(black_box(Box::new(loaded(load, &strings))));
    watch(0);
    assert_eq!(BOXES.take(), 1);
    (FREED.take(), Vec::new())
}

/// The places that two plays show, and those that two loads show. A first play makes the tables that crates keep.
fn both(play: impl Fn(u64) -> (Left, Strings), load: Option<Load>) -> [Vec<usize>; 2] {
    let strings = play(1).1;
    let [a, b] = [1, 2].map(|x| inside(|| play(x).0));
    let loads = load.map(|load| [1, 2].map(|mask| inside(|| masked(load, &strings, mask))));
    [found(&a, &b), loads.map_or(Vec::new(), |[a, b]| found(&a, &b))]
}

#[test]
fn runs_and_stores_free_no_byte_of_a_secret() {
    let set = [0, 1, 2, 3, 4, 5, 6];
    for (sets, large) in [(&[31][..], false), (&[], false), (&[], true)] {
        let load: Load = if large { lab::load } else { store::load };
        let one = |x: u64| {
            let describe = |keys: &[Vec<u8>]| store::describe(&common::list(&[1], sets), 192, keys).unwrap();
            let start = |seed, i, d, fresh| {
                (if large { lab::start } else { run::KeyGen::start })(seed, i, d, 1, fresh)
            };
            let keys = |s: &Strings| assert!(loaded(load, s).keys(&[(1, &set[..5])], &Alone).is_ok());
            play!(run, 7, x, describe, start, if large { lab::relay } else { run::Relay::new }, keys)
        };
        assert_eq!(both(one, Some(load)), [[], []], "version 1, {sets:?} {large}");
        // The control: two bytes of a pair key beside a small field.
        let [mut a, mut b] = [1, 2].map(|x| inside(|| one(x)));
        for (left, [_, record, stored, _]) in [&mut a, &mut b] {
            left.0.extend([&[1][..], &stored[2 + record.len()..][..2], &[0; 5]].concat());
        }
        assert_eq!(found(&a.0, &b.0), [a.0.0.len() - 8]);
    }
    #[cfg(feature = "joined")]
    for (kind, sets) in [(1, &[127][..]), (1, &[]), (3, &[127]), (3, &[])] {
        use glaze_joined::{form::Form, keys::List};
        let list = List::formed(Form { kind, level: 192 }, &[211], sets).unwrap();
        let keys =
            |load: Load, s: &Strings| assert!(loaded(load, s).joined_keys(&[(211, &set)], &Alone).is_ok());
        let two = |x: u64| {
            let describe = |keys: &[Vec<u8>]| store::describe_joined(&list, keys).unwrap();
            let start = |seed, i, d, fresh| run::KeyGen::start(seed, i, d, 1, fresh);
            play!(run, 10, x, describe, start, run::Relay::new, |s| keys(store::load, s))
        };
        let four = |x: u64| {
            let describe = |keys: &[Vec<u8>]| store::formed::describe(&list, keys).unwrap();
            let start = |seed, i, d, fresh| run::formed::KeyGen::start(seed, i, d, &common::BUILD, 1, fresh);
            play!(run::formed, 10, x, describe, start, run::formed::Relay::new, |s| keys(
                store::formed::load,
                s
            ))
        };
        assert!(kind > 1 || both(two, Some(store::load)) == [[], []], "version 2, {sets:?}");
        assert_eq!(both(four, Some(store::formed::load)), [[], []], "version 4, kind {kind}, {sets:?}");
    }
    // The store of version 3 and its keys are those of glaze-groups.
    #[cfg(feature = "groups")]
    for sets in [&[127][..], &[]] {
        let list = glaze_joined::keys::List::formed(glaze_joined::form::Form::PLAIN, &[148], sets).unwrap();
        let three = |x: u64| {
            let describe = |keys: &[Vec<u8>]| run::groups::describe(&list, keys).unwrap();
            let start = |seed, i, d, fresh| run::groups::KeyGen::start(seed, i, d, 1, fresh);
            let load = |s: &Strings| {
                assert!(run::groups::load(&s[0], (&store::kid(&s[1]), 1), &s[2], &s[3]).is_ok())
            };
            play!(run::groups, 10, x, describe, start, run::groups::Relay::new, load)
        };
        assert_eq!(both(three, None), [[], []], "version 3, {sets:?}");
    }
}
