//! A refusal of a block that grows with the seeds, pieces, groups or sets of the key ends a call of a run, a load or a
//! key with Own, and so does one in a round of the relay or of the keys in a description. A plain vector would abort the process.
#![allow(unsafe_code)]
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod keys;

use glaze_helped::Abort;
use glaze_helped::keygen::{self, KeyGen, Next, Relay};
use glaze_helped::rows::{Kind, Plan, find, find_dealt};
use mldsa::keccak::Xof;
use pingo::params::choose;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};

thread_local! {
    /// How many blocks of any size pass on this thread before one is refused.
    static LEFT: Cell<Option<usize>> = const { Cell::new(None) };
}

static ON: AtomicBool = AtomicBool::new(false);
/// The sizes of the blocks of a watched call. A block under 128 bytes is neither noted nor refused.
static SEEN: [AtomicUsize; 1 << 16] = [const { AtomicUsize::new(0) }; 1 << 16];
static COUNT: AtomicUsize = AtomicUsize::new(0);
/// The size to refuse, and how many blocks of it pass first.
static SIZE: AtomicUsize = AtomicUsize::new(0);
static SPARED: AtomicUsize = AtomicUsize::new(0);

struct Refusing;

// SAFETY: a call goes to the system's allocator with the same arguments, or gives null, which means a refusal.
unsafe impl GlobalAlloc for Refusing {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if LEFT.try_with(|x| x.replace(x.get().and_then(|n| n.checked_sub(1)))) == Ok(Some(0)) {
            return std::ptr::null_mut();
        }
        if ON.load(Relaxed) && layout.size() >= 128 {
            SEEN[COUNT.fetch_add(1, Relaxed) % SEEN.len()].store(layout.size(), Relaxed);
            if layout.size() == SIZE.load(Relaxed) && SPARED.fetch_sub(1, Relaxed) == 0 {
                return std::ptr::null_mut();
            }
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, old: *mut u8, layout: Layout) {
        unsafe { System.dealloc(old, layout) }
    }
}

#[global_allocator]
static REFUSING: Refusing = Refusing;

/// The counts of blocks by size.
type Sizes = BTreeMap<usize, usize>;

/// Runs a call with one block refused, or none at the size 0.
fn watched<T>(
    size: usize,
    spared: usize,
    call: impl FnOnce() -> Result<T, Abort>,
) -> (Result<T, Abort>, Sizes) {
    COUNT.store(0, Relaxed);
    SIZE.store(size, Relaxed);
    SPARED.store(spared, Relaxed);
    ON.store(true, Relaxed);
    let out = call();
    ON.store(false, Relaxed);
    let (count, mut sizes) = (COUNT.load(Relaxed), Sizes::new());
    assert!(count <= SEEN.len());
    SEEN[..count].iter().for_each(|x| *sizes.entry(x.load(Relaxed)).or_default() += 1);
    (out, sizes)
}

/// What party 0 reads in a run that passes.
struct Tape {
    plan: Plan,
    description: Vec<u8>,
    fresh: u8,
    first: usize,
    replies: Vec<Vec<u8>>,
    string: Vec<u8>,
}

fn start(description: &[u8], i: usize, fresh: u8) -> Result<(KeyGen, Vec<u8>), Abort> {
    KeyGen::start(&[i as u8; 64], &keygen::digest(description), i, description, &[fresh; 64])
}

fn run(plan: &Plan, fresh: u8) -> Option<Tape> {
    let n = plan.row().base.n;
    let enrolled: Vec<_> = (0..n).map(|i| keygen::enrol(&[i as u8; 64])).collect();
    let description = keygen::describe(plan, &enrolled).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) =
        (0..n).map(|i| start(&description, i, fresh).unwrap()).unzip();
    let (mut relay, first) = (Relay::new(&description).unwrap(), sent[0].len());
    let (mut replies, mut disks) = (Vec::new(), Vec::new());
    for _ in 1..5 {
        let all = relay.round(&core::mem::take(&mut sent)).unwrap();
        for (k, reply) in core::mem::take(&mut runs).into_iter().zip(&all) {
            match k.reply(reply).ok()? {
                Next::Send(k, out) => (runs.push(*k), sent.push(out)).0,
                Next::Certify(_, stored, out) => (disks.push(stored), sent.push(out)).0,
            }
        }
        replies.push(all[0].clone());
    }
    replies.push(relay.round(&sent).unwrap().swap_remove(0));
    Some(Tape { plan: plan.clone(), description, fresh, first, replies, string: disks[0].to_vec() })
}

impl Tape {
    fn new(plan: &Plan) -> Tape {
        (0..).find_map(|fresh| run(plan, fresh)).unwrap()
    }

    /// The rounds of the relay, with each block of any size refused in turn. A refusal changes nothing, so the replies
    /// are those of the tape.
    fn relayed(&self) {
        let (d, n) = (&self.description, self.plan.row().base.n);
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..n).map(|i| start(d, i, self.fresh).unwrap()).unzip();
        let mut relay = Relay::new(d).unwrap();
        for round in 0..5 {
            let mut refused = 0;
            let replies = loop {
                LEFT.set(Some(refused));
                let out = relay.round(&sent);
                match (LEFT.take(), out) {
                    (None, out) => assert_eq!(out.err(), Some(Abort::Own)),
                    (_, out) => break out.unwrap(),
                }
                refused += 1;
            };
            assert!(replies[0] == self.replies[round] && refused > 2 * n, "{round}");
            sent.clear();
            for (k, reply) in core::mem::take(&mut runs).into_iter().zip(&replies) {
                match k.reply(reply).unwrap() {
                    Next::Send(k, out) => (runs.push(*k), sent.push(out)).0,
                    Next::Certify(_, _, out) => sent.push(out),
                }
            }
        }
        let enrolled: Vec<_> = (0..n).map(|i| keygen::enrol(&[i as u8; 64])).collect();
        let described = |size| watched(size, 0, || keygen::describe(&self.plan, &enrolled)).0;
        assert!(described(0).as_ref() == Ok(d) && described(d.len()) == Err(Abort::Own));
    }

    /// Call number c: the five rounds, the load, and the key for a signer set.
    fn call(&self, c: usize, size: usize, spared: usize) -> (Option<Abort>, Sizes) {
        let (d, kid) = (&self.description, keygen::named(&self.description, &self.string).unwrap().1);
        let load = || keygen::load(d, (&kid, 0), &self.string, &self.replies[4]);
        let end = |x: (Result<(), Abort>, Sizes)| (x.0.err(), x.1);
        if c == 0 {
            return end(watched(size, spared, || start(d, 0, self.fresh).map(drop)));
        } else if c == 5 {
            return end(watched(size, spared, || load().map(drop)));
        } else if c == 6 && self.plan.row().dealt {
            let store = load().unwrap();
            return end(watched(size, spared, || store.dealt_key().map(drop)));
        } else if c == 6 {
            let (store, (set, named)) = (load().unwrap(), keys::sets(&self.plan, 0));
            return end(watched(size, spared, || store.key(&set, &named).map(drop)));
        }
        let mut k = start(d, 0, self.fresh).unwrap().0;
        for reply in &self.replies[..c - 1] {
            let Ok(Next::Send(next, _)) = k.reply(reply) else { panic!("a message") };
            k = *next;
        }
        end(watched(size, spared, || k.reply(&self.replies[c - 1]).map(drop)))
    }
}

/// A share or a rest.
const SUM: usize = 11 * 256 * 8;

/// Refuses the first three and the last block of each listed size, and of each other size over 1,000 bytes that the same
/// call on the small row does not take. Vectors that double, such as the tables of a sampler, and the sizes in plain
/// have no fallback.
fn refuse(small: &Tape, large: &Tape, listed: [&[usize]; 7], plain: &[usize]) {
    for (c, listed) in listed.into_iter().enumerate() {
        let ((none, fixed), (passes, seen)) = (small.call(c, 0, 0), large.call(c, 0, 0));
        assert_eq!([none, passes], [None; 2]);
        assert!(listed.iter().all(|x| seen.contains_key(x)), "{c} {seen:?}");
        for (&size, &count) in &seen {
            let grown = size > 1000 && !fixed.contains_key(&size) && !size.is_power_of_two();
            if listed.contains(&size) || size > 110_000 || (grown && !(c == 6 && plain.contains(&size))) {
                for spared in (0..count).filter(|&x| x < 3 || x == count - 1) {
                    assert_eq!(large.call(c, size, spared).0, Some(Abort::Own), "{c} {size} {spared}");
                }
            }
        }
    }
}

#[test]
fn refused_memory_ends_the_call() {
    let xof = size_of::<Xof>();
    let ramp = |n, active| Tape::new(&keys::plan(&find(Kind::Ramp, false, n, active).unwrap()));
    // At 11 holders the seeds serve groups of six, the pieces have three holders and nine signers are active.
    let (small, large) = (ramp(5, 3), ramp(11, 9));
    small.relayed();
    let (all, held, pieces, sets) = (choose(11, 6), choose(10, 5), choose(11, 3), choose(11, 2));
    let lists = [8 * pieces, 16 * pieces];
    let first = [4160 * 11, 8 * all, 16 * all, 8 * held, 32 * held, large.first, lists[0], lists[1]];
    let check = [8 * sets, 48 * choose(10, 8), lists[0], lists[1]];
    let load = [4160 * 11, 8 * all, 8 * held, 32 * held, lists[0], lists[1]];
    let key = [4 << 11, xof * held, 32 * held, 8 * sets, lists[0], lists[1]];
    let groups = large.plan.seeded().unwrap();
    let dealt_by =
        |j| (0..all).filter(|&m| groups[m] & 1 == 1 && keys::members(groups[m])[m % 6] == j).count();
    let parcels: Vec<usize> = (1..11).map(|j| 32 * dealt_by(j)).filter(|&x| x > 64 * 11).collect();
    assert!(parcels.len() >= 2);
    let (entries, string) = ([8000 * 11], [large.string.len()]);
    refuse(&small, &large, [&first, &parcels, &check, &entries, &string, &load, &key], &[8 * held]);
    // The length of the first message depends on the party, and each is reserved whole.
    let sent = |i| start(&large.description, i, large.fresh).unwrap().1;
    assert!((0..11).map(sent).all(|m| m.capacity() == m.len()));
    // Holders and dealers have one size, and the sums come first among the blocks of their size.
    assert_eq!(large.call(0, 0, 0).1[&(8 * held)], 2);
    for (c, spared) in [(2, 0), (2, 2 * choose(10, 8) - 1), (6, 0), (6, 17)] {
        assert_eq!(large.call(c, SUM, spared).0, Some(Abort::Own));
    }
    let dealt = |n, cell, a| Tape::new(&Plan::dealt(&find_dealt(n, cell).unwrap(), a + 1, a).unwrap());
    let (small, large) = (dealt(5, 11, 2), dealt(7, 10, 3));
    let groups = 1 + 6 + 15 + 20;
    refuse(&small, &large, [&[], &[], &[], &[], &[], &[], &[4 * groups, xof * groups, 32 * groups]], &[]);
    assert_eq!(large.call(6, SUM, 1).0, Some(Abort::Own));
}
