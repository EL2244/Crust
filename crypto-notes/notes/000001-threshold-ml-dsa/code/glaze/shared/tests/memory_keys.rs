//! An allocator that refuses a block ends a call of key generation, of a relay, a load or Store::key with Own, and not the
//! process. This holds for each block that grows with the seeds or groups of the key and for each block over the floor.
#[path = "common/tape.rs"]
mod tape;

use mldsa::keccak::Xof;
use pingo::bound::{self, Form};
use pingo::key::{Group, Store};
use pingo::{Abort, key, keygen, params};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use tape::Tape;

/// The work space of the sampler and a group lie under it, and have no fallback.
const FLOOR: usize = 110_000;
/// Lists with one entry for each of ten parties or for each turn lie under it.
const SMALL: usize = 650;
const MOST: usize = 1 << 16;
/// The sizes of the blocks of the watched call, in order, their count, and the number of the block to refuse.
static SIZES: [AtomicUsize; MOST] = [const { AtomicUsize::new(0) }; MOST];
static COUNT: AtomicUsize = AtomicUsize::new(usize::MAX);
static REFUSE: AtomicUsize = AtomicUsize::new(usize::MAX);
/// The least size that is watched.
static LEAST: AtomicUsize = AtomicUsize::new(SMALL);

thread_local! {
    /// Whether the thread runs a watched call.
    static ON: Cell<bool> = const { Cell::new(false) };
}

struct Watch;

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator with the same arguments, or gives the null pointer.
unsafe impl GlobalAlloc for Watch {
    unsafe fn alloc(&self, block: Layout) -> *mut u8 {
        let at = if ON.try_with(Cell::get) == Ok(true) { COUNT.load(Relaxed) } else { MOST };
        if at < MOST && block.size() >= LEAST.load(Relaxed) {
            SIZES[at].store(block.size(), Relaxed);
            COUNT.store(at + 1, Relaxed);
            if at == REFUSE.load(Relaxed) {
                return std::ptr::null_mut();
            }
        }
        unsafe { System.alloc(block) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Layout) {
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static WATCH: Watch = Watch;

/// Runs a call with one block refused, and gives its result and the sizes of its blocks.
fn watched<T>(refuse: usize, call: impl FnOnce() -> T) -> (T, Vec<usize>) {
    REFUSE.store(refuse, Relaxed);
    COUNT.store(0, Relaxed);
    ON.set(true);
    let out = call();
    ON.set(false);
    let count = COUNT.swap(usize::MAX, Relaxed);
    assert!(count < MOST);
    (out, SIZES[..count].iter().map(|s| s.load(Relaxed)).collect())
}

/// Call 0 is round 1, the calls 1 to 4 are the replies, 5 is the load, 6 the key of a signer set, 7 the description, 8
/// the start of a relay and 9 that of a plain run in parts.
fn call(t: &Tape, which: usize, refuse: usize) -> (Option<Abort>, Vec<usize>) {
    let (set, kid, d): (Vec<usize>, _, _) = ((0..t.row.t).collect(), t.kid(), &t.description);
    let keys: Vec<_> = d[161..].chunks(4160).map(<[u8]>::to_vec).collect();
    let plain = [&[1], &d[1..]].concat();
    match which {
        7 => watched(refuse, || match t.form {
            None => keygen::describe(&t.row, &keys).err(),
            Some(form) => bound::describe(form, &t.row, &keys).err(),
        }),
        8 if t.form.is_none() => watched(refuse, || keygen::Relay::new(d).err()),
        8 => watched(refuse, || bound::Relay::new(d).err()),
        9 => watched(refuse, || keygen::Parted::start_under(&[0; 64], 0, &plain, &[9; 64], &[0; 64]).err()),
        0 => watched(refuse, || t.start(0).err()),
        5 => watched(refuse, || t.load((&kid, 0), 0, |_| ()).err()),
        6 => t.load((&kid, 0), 0, |s| watched(refuse, || s.key(&set).err())).unwrap(),
        _ => {
            let mut run = t.start(0).unwrap().0;
            for r in 1..which {
                run = Tape::reply(run, &t.replies[r - 1]).unwrap().0.ok().unwrap();
            }
            watched(refuse, || Tape::reply(run, &t.replies[which - 1]).err())
        }
    }
}

/// The rounds of a relay, with each block of any size refused in turn. A refusal changes nothing, so the replies are
/// those of the tape.
fn relayed(t: &Tape) {
    let (mut plain, mut other) =
        (keygen::Relay::new(&t.description).ok(), bound::Relay::new(&t.description).ok());
    let mut relay = |sent: &[Vec<u8>]| match (&mut plain, &mut other) {
        (Some(r), _) => r.round(sent),
        (_, r) => r.as_mut().unwrap().round(sent),
    };
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..t.row.n).map(|i| t.start(i).unwrap()).unzip();
    for round in 0..5 {
        LEAST.store(1, Relaxed);
        let (mut refused, mut out) = (0, watched(0, || relay(&sent)));
        while out.0 == Err(Abort::Own) {
            assert_eq!(out.1.len(), refused + 1);
            refused += 1;
            out = watched(refused, || relay(&sent));
        }
        LEAST.store(SMALL, Relaxed);
        let replies = out.0.unwrap();
        assert!(replies[0] == t.replies[round] && refused == out.1.len() && refused > t.row.n, "{round}");
        sent.clear();
        for (k, reply) in std::mem::take(&mut runs).into_iter().zip(&replies) {
            let (next, out) = Tape::reply(k, reply).unwrap();
            runs.extend(next.ok());
            sent.push(out);
        }
    }
}

/// The cap is one for the process, so one test plays all cases.
#[test]
fn refused_memory_ends_the_call_alone() {
    let (small, row) = (params::row(5, 5, 3).unwrap(), params::row(7, 10, 7).unwrap());
    // All seeds, those of a party, groups with estimates, and the lines of the tables of the key check.
    let (all, held, groups, lines, extra) = (210, 84, 120, 130, 46);
    let check =
        [8 * groups, 32 * groups, 8 * held, 512 * held, 128 * lines, 128 * extra, 1024 * held, 2048 * held];
    let draws = [4 * 320 * 136, 16 * 11 * 1024];
    for form in [None, Some(Form::Bound), Some(Form::Late)] {
        let (fixed, t) = (Tape::new(small, form, 0), Tape::new(row, form, 0));
        let keys = t.description.len() - 161;
        let copies: &[usize] = if form.is_none() { &[keys] } else { &[keys, keys + 161] };
        let (late, early) = (&[&check[..], &draws].concat()[..], &draws[..1]);
        let wanted = [
            [copies, &[8 * all, 16 * all, 8 * held, 32 * held, t.start(0).unwrap().1.len()]].concat(),
            Vec::new(),
            if form.is_none() { late } else { early }.to_vec(),
            vec![8000 * row.n],
            [if form.is_none() { &[][..] } else { late }, &[t.stored[0].len()]].concat(),
            [copies, &[8 * all, 8 * held, 32 * held]].concat(),
            vec![8 * groups, 32 * groups, 4 * 8 * 2816, 32 * 11 * 1024, draws[0]],
            vec![keys + 161],
            [copies, &[8 * all, 16 * all]].concat(),
            vec![keys, keys + 161, 8 * all, 16 * all, 8 * held, 32 * held],
        ];
        relayed(&t);
        for which in 0..10 {
            let (same, (end, sizes)) = (call(&fixed, which, usize::MAX).1, call(&t, which, usize::MAX));
            assert_eq!(end, None);
            // The first and the last block of each size. Tables of samplers grow by doubling.
            let mut places = BTreeMap::new();
            for (at, &size) in sizes.iter().enumerate() {
                if size > FLOOR || !(same.contains(&size) || size.is_power_of_two()) {
                    places.entry(size).or_insert([at, at])[1] = at;
                }
            }
            for size in &wanted[which] {
                assert!(places.contains_key(size), "{form:?} {which} {size} {:?}", places.keys());
            }
            for (size, at) in places {
                for at in at {
                    // The call ends there, and asks for no further block.
                    let (end, asked) = call(&t, which, at);
                    assert_eq!((end, asked.len()), (Some(Abort::Own), at + 1), "{form:?} {which} {size}");
                }
            }
        }
        // Each noise has a small block of its own, and their count grows with the row.
        let sizes = call(&t, 6, usize::MAX).1;
        let noises: Vec<_> = (0..sizes.len()).filter(|&at| sizes[at] == 11 * 1024).collect();
        assert_eq!(noises.len(), 36);
        // The block of the four streams is taken once, before the pass.
        assert_eq!(sizes.iter().filter(|&&s| s == draws[0]).count(), 1);
        for at in [noises[0], noises[35]] {
            assert_eq!(call(&t, 6, at).0, Some(Abort::Own));
        }
    }
    // The parcels among 13 parties. Each follows its ciphertext.
    let t = Tape::described(params::row(9, 13, 7).unwrap(), None, 0);
    let sent: Vec<_> = (0..13).map(|i| t.start(i).unwrap().1).collect();
    // The length of the first message depends on the party, and each is reserved whole.
    assert!(sent.iter().all(|m| m.capacity() == m.len()));
    let reply = keygen::Relay::new(&t.description).unwrap().round(&sent).unwrap().swap_remove(0);
    let second = |refuse| {
        let run = t.start(0).unwrap().0;
        watched(refuse, || Tape::reply(run, &reply).err())
    };
    let sizes = second(usize::MAX).1;
    let parcels: Vec<_> = (1..sizes.len()).filter(|&at| sizes[at - 1] == 1568).collect();
    assert_eq!(parcels.iter().map(|&at| sizes[at] + 1600).sum::<usize>(), reply.len() - 64 * 13);
    for at in [parcels[0], parcels[11]] {
        assert_eq!(second(at).0, Some(Abort::Own));
    }
    // The tables for the seeds of 13 signers, on a store of zeros.
    let (row, set): (_, Vec<usize>) = (params::row(13, 19, 13).unwrap(), (0..13).collect());
    let record = key::record([&[1; 64]; 4], &[2; 32], &[0; 2816], &[[0; 256]; 6]);
    let group = Arc::new(Group::dealt(&row, &[1; 64], &record).unwrap());
    let store = Store::dealt(group, 0, vec![0; 32 * 18_564]).unwrap();
    let (end, sizes) = watched(usize::MAX, || store.group_seeds(&set).err());
    assert_eq!(end, None);
    for size in [4 << 13, 924 * size_of::<Xof>(), 924 * 32] {
        let at = sizes.iter().position(|&s| s == size).unwrap();
        assert_eq!(watched(at, || store.group_seeds(&set).err()).0, Some(Abort::Own));
    }
}
