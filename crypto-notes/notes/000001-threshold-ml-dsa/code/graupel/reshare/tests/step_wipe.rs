//! What each single call of a resharing leaves in freed heap and in dead stack. The test forms the secrets of a run
//! from the crate's hashes, holds them against the messages of the run, and seeks them after each call.
#![cfg(target_os = "linux")]
#![allow(unsafe_code)]
#[path = "../../core/tests/common/mod.rs"]
mod common;

use common::clear::{self, Clear};
use graupel::Abort::{
    self, BadTag, BadTask, Malformed, OwnEntryChanged, SharesFalse, SharesInconsistent, WrongTable,
};
use graupel::dealer::{Dealt, deal_with};
use graupel::key::KeyShare;
use graupel::mark::{NAME, name};
use graupel::sampler::weighted;
use graupel::sharing::{self, lagrange};
use graupel::table::Table;
use graupel_fhe::opening::{DEGREE, PRIMES, Words};
use graupel_reshare::{
    Committee, Coordinator, NewListed, NewStored, hash, kem_public_key, start_new, start_old,
};
use harness::seed::fixed;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::hint::black_box;
use std::os::unix::fs::FileExt;
use zeroize::Zeroizing;

/// Each 8 bytes in a row of a secret string, and each two values in a row of a secret vector modulo Q. Both stand
/// under a mask, so that the lists hold no copy. States of a hash, the keys inside ML-KEM and values inside a transform
/// are not among them.
#[derive(Default)]
struct Secrets {
    strings: HashSet<u64>,
    pairs: HashSet<u64>,
}

const MASK: u64 = 0x5a5a_5a5a_5a5a_5a5a;
const PAINT: u8 = 0xa5;

fn word(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

impl Secrets {
    /// Windows with four or more zero bytes are left out, since zeros beside an address can match them.
    fn strings(&mut self, list: &[&[u8]]) {
        let windows = list.iter().flat_map(|bytes| bytes.windows(8));
        let rich = windows.filter(|x| x.iter().filter(|&&b| b == 0).count() < 4);
        self.strings.extend(rich.map(|x| word(x) ^ MASK));
    }

    fn vectors(&mut self, list: &[&[u32]]) {
        let pairs = list.iter().flat_map(|x| x.windows(2));
        self.pairs.extend(pairs.map(|w| (w[0] as u64 | (w[1] as u64) << 28) ^ MASK));
    }

    /// The places at which 8 bytes of a string stand, or two values of a vector in 28, 32 or 64 bits each.
    fn found(&self, bytes: &[u8]) -> usize {
        let pair = |low: u64, high: u64| {
            (low | high) >> 28 == 0 && self.pairs.contains(&((low | high << 28) ^ MASK))
        };
        let at = |k: usize| {
            let x = word(&bytes[k..]);
            x != 0
                && x != u64::from_le_bytes([PAINT; 8])
                && (self.strings.contains(&(x ^ MASK))
                    || pair(x & 0x0fff_ffff, x >> 28 & 0x0fff_ffff)
                    || pair(x & 0xffff_ffff, x >> 32)
                    || k + 16 <= bytes.len() && pair(x, word(&bytes[k + 8..])))
        };
        (0..bytes.len().saturating_sub(7)).filter(|&k| at(k)).count()
    }
}

thread_local! {
    static SOUGHT: Cell<*const Secrets> = const { Cell::new(std::ptr::null()) };
    static FOUND: Cell<usize> = const { Cell::new(0) };
}

/// An allocator that searches each block before it frees it. A block that grows always moves.
struct Search;

#[global_allocator]
static SEARCH: Search = Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Some(secrets) = SOUGHT.try_with(Cell::get).ok().and_then(|sought| unsafe { sought.as_ref() }) {
            FOUND.set(
                FOUND.get() + secrets.found(unsafe { std::slice::from_raw_parts(block, layout.size()) }),
            );
        }
        unsafe { System.dealloc(block, layout) }
    }
}

fn in_freed_heap<T>(secrets: &Secrets, work: impl FnOnce() -> T) -> (T, usize) {
    FOUND.set(0);
    SOUGHT.set(secrets);
    let out = work();
    SOUGHT.set(std::ptr::null());
    (out, FOUND.get())
}

/// Bytes of stack that are read, more than any call uses.
const DEPTH: usize = 1 << 20;
/// The bytes below the caller in which a wipe must begin. Above the wipe lie the call's arguments and its result.
const OWN: usize = 16 << 10;
/// The bytes that a step of the run overwrites, and those that a call on a record overwrites.
const STEP: usize = 1 << 17;
const RECORD: usize = 1 << 14;

#[inline(never)]
fn here() -> u64 {
    let x = 0u8;
    black_box(&raw const x) as u64
}

#[inline(never)]
fn paint() {
    black_box(&mut [PAINT; DEPTH + (1 << 16)]);
}

/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn below_room(f: &mut dyn FnMut()) -> u64 {
    let room = [0u8; 1 << 14];
    black_box(&room);
    let top = here();
    black_box(f)();
    black_box(&room);
    top
}

/// The result of a call on a new thread with a painted stack, and the stack below its caller, lowest byte first.
fn dead<T: Send>(call: impl FnOnce() -> T + Send) -> (T, Vec<u8>) {
    // Call and result lie with this thread, so that no call of the allocator follows and covers what is left.
    let (mut call, mut out) = (Some(call), None);
    let read = || {
        let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
        paint();
        let top = below_room(&mut || out = Some(call.take().unwrap()()));
        memory.read_exact_at(&mut stack, top - DEPTH as u64).unwrap();
        stack
    };
    let thread = std::thread::Builder::new().stack_size(8 << 20);
    let stack = std::thread::scope(|scope| thread.spawn_scoped(scope, read).unwrap().join().unwrap());
    (out.unwrap(), stack)
}

/// Whether a wipe of this many bytes began near the caller and less than 64 bytes are left further down, as the frames
/// of wipes leave them. The caller's next frames take the top of the zeros.
fn overwritten(stack: &[u8], wipes: usize) -> bool {
    let (mut run, mut longest) = (0, 0);
    for (k, &byte) in stack.iter().enumerate() {
        run = if byte == 0 { run + 1 } else { 0 };
        longest = if k >= DEPTH - OWN { longest.max(run) } else { 0 };
    }
    let left = stack[..DEPTH - OWN].iter().filter(|&&b| b != PAINT && b != 0).count();
    longest + 1024 >= wipes && left < 64
}

/// What is read after each call.
#[derive(Clone, Copy)]
enum Probe<'a> {
    Nothing,
    Heap(&'a Secrets),
    Stack(&'a Secrets),
}

impl Probe<'_> {
    fn call<T: Send>(self, name: &str, wipes: usize, call: impl FnOnce() -> T + Send) -> T {
        match self {
            Probe::Nothing => call(),
            Probe::Heap(secrets) => {
                let (out, found) = in_freed_heap(secrets, call);
                assert_eq!(found, 0, "{name}");
                out
            }
            Probe::Stack(secrets) => {
                let (out, stack) = dead(call);
                assert_eq!((secrets.found(&stack), overwritten(&stack, wipes)), (0, true), "{name}");
                out
            }
        }
    }
}

/// A key of 2 of 3 that moves from parties 1 and 3 to 3 of 4. The six places of the run are those of the two old
/// signers and then of the new parties.
struct World {
    dealt: Dealt,
    table: Table<Clear>,
    /// The table of another key.
    other: Table<Clear>,
    old: Committee,
    new: Committee,
    hosts: Vec<[u8; 64]>,
    fresh: Vec<[u8; 48]>,
    lasting: Vec<[u8; 32]>,
}

const SIGNERS: [u8; 2] = [1, 3];
const NUMBERS: [usize; 6] = [1, 3, 129, 130, 131, 132];
const POINT: usize = DEGREE + 40;

fn world() -> World {
    let mut hosts: Vec<[u8; 64]> = (0..7).map(|k| fixed("host", k)).collect();
    let committee = |threshold, order, hosts: &[[u8; 64]]| Committee {
        threshold,
        order,
        keys: hosts.iter().map(kem_public_key).collect(),
    };
    let (old, new) = (committee(2, 0, &hosts[..3]), committee(3, 1, &hosts[3..]));
    let [mut dealt, other] = [0, 1].map(|k| {
        deal_with(2, 3, &fixed("graupel/wipe key", k), &mut |secrets, table| {
            table.extend_from_slice(&clear::part(secrets))
        })
    });
    old.register(&mut dealt).unwrap();
    let [table, other] = [&dealt, &other].map(|x| Table::load_with(&x.table, Clear::load).unwrap());
    hosts.remove(1);
    let mut lasting: Vec<[u8; 32]> = (0..6).map(|k| fixed("lasting", k)).collect();
    (0..2).for_each(|k| lasting[k] = *dealt.shares[2 * k].coin_key());
    World {
        dealt,
        table,
        other,
        old,
        new,
        hosts,
        fresh: (0..6).map(|k| fixed("fresh", k)).collect(),
        lasting,
    }
}

/// The request, the messages of rounds 1, 3, 4 and 6, the tags of rounds 2, 3 and 5, and what the new parties store.
struct Seen {
    task: Vec<u8>,
    greetings: Vec<Vec<u8>>,
    dealings: Vec<Vec<u8>>,
    fresh: Vec<u8>,
    lists: Vec<Vec<u8>>,
    tags: Vec<u8>,
    stored: Vec<(KeyShare, NewStored)>,
}

/// A step, a change of the reply to its last participant, and the refusal that follows.
type Fault = (&'static str, fn(&mut Vec<u8>), Abort);

/// Adds a number to the first value of each list.
fn shift(lists: &mut [u8], by: [u64; 4]) {
    for (list, by) in lists.chunks_mut(sharing::length(40)).zip(by) {
        let mut values = sharing::read(list, 40).unwrap();
        values[0] = ((values[0] as u64 + by) % PRIMES[0]) as u32;
        list.copy_from_slice(&sharing::write(&values));
    }
}

/// Refusals that end a run. At the last two the table is another one and the place is taken.
const FAULTS: [Fault; 20] = [
    ("join old", |x| x.push(0), Malformed),
    ("join new", |x| x.push(0), Malformed),
    ("deal", |x| x.push(0), Malformed),
    ("add", |x| x.push(0), Malformed),
    ("weigh", |x| x.push(0), Malformed),
    ("list", |x| x.push(0), Malformed),
    ("store", |x| x.push(0), Malformed),
    ("join old", |x| x[64] ^= 1, OwnEntryChanged),
    ("join new", |x| x[5 * 64] ^= 1, OwnEntryChanged),
    ("deal", |x| x[0] ^= 1, BadTag),
    ("add", |x| x[0] ^= 1, BadTag),
    ("add", |x| x.last_chunk_mut::<4>().unwrap().fill(255), Malformed),
    ("weigh", |x| x[3 * 64] ^= 1, OwnEntryChanged),
    ("list", |x| x[0] ^= 1, BadTag),
    ("store", |x| x.last_chunk_mut::<4>().unwrap().fill(255), Malformed),
    ("store", |x| shift(x, [0, 0, 0, 1]), OwnEntryChanged),
    ("store", |x| shift(x, [1, 0, 0, 0]), SharesInconsistent),
    ("store", |x| shift(x, [3, 2, 1, 0]), SharesFalse),
    ("list", |_| (), WrongTable),
    ("store", |_| (), BadTask),
];

/// Each state's step on its reply. At the step of a fault the last state refuses, the others are dropped, and the run
/// ends. The steps before it are not probed.
fn step<S: Send, T: Send, M: Send>(
    (probe, fault): (Probe, Option<Fault>),
    name: &str,
    mut states: Vec<S>,
    replies: &[Vec<u8>],
    f: impl Fn(S, &[u8]) -> Result<(T, M), Abort> + Sync,
) -> Option<(Vec<T>, Vec<M>)> {
    if let Some((_, change, abort)) = fault.filter(|fault| fault.0 == name) {
        let (last, mut reply) = (states.pop().unwrap(), replies.last().unwrap().clone());
        change(&mut reply);
        assert_eq!(probe.call(name, STEP, || f(last, &reply).err()), Some(abort), "{name}");
        states.into_iter().for_each(|state| probe.call("drop", 0, || drop(state)));
        return None;
    }
    let probe = if fault.is_none() { probe } else { Probe::Nothing };
    Some(states.into_iter().zip(replies).map(|(s, r)| probe.call(name, STEP, || f(s, r).unwrap())).unzip())
}

/// One run. With no fault it also probes refused calls that end nothing.
fn run(w: &World, probe: Probe, fault: Option<Fault>) -> Option<Seen> {
    let (group, ring, table, how) = (&w.dealt.group, w.table.ring(), &w.table, (probe, fault));
    let probe = if fault.is_none() { probe } else { Probe::Nothing };
    let (mut coordinator, task) = Coordinator::start(group, &w.old, &w.new, &SIGNERS).unwrap();
    let taken: [[u8; NAME]; 1] = [[&[0; 64][..], &w.new.hash(), &[4]].concat().try_into().unwrap()];
    let old = |k: usize, host| start_old(&w.dealt.shares[2 * k], host, &w.old, &w.new, &task, &w.fresh[k]);
    let new = |k: usize, standing| {
        let (host, lasting, index) = (&w.hosts[k], &w.lasting[k], k as u8 - 1);
        start_new(host, lasting, index, standing, group, table, &w.old, &w.new, &task, &w.fresh[k])
    };
    let (share, host, fresh) = (&w.dealt.shares[0], &w.hosts[0], &w.fresh[0]);
    probe.call("kem_public_key", STEP, || kem_public_key(host));
    let refused = [
        probe.call("start_old", STEP, || start_old(share, host, &w.old, &w.new, &[], fresh).err()),
        probe.call("start_old", STEP, || old(0, &w.hosts[1]).err()),
        probe.call("start_new", STEP, || new(5, &taken).err()),
        probe.call("start_new", STEP, || {
            start_new(host, &w.lasting[2], 1, &[], group, table, &w.old, &w.new, &task, fresh).err()
        }),
    ];
    assert_eq!(refused, [Some(BadTask); 4]);
    let (olds, mut greetings): (Vec<_>, Vec<_>) =
        (0..2).map(|k| probe.call("start_old", STEP, || old(k, &w.hosts[k]).unwrap())).unzip();
    let (news, more): (Vec<_>, Vec<_>) =
        (2..6).map(|k| probe.call("start_new", STEP, || new(k, &[]).unwrap())).unzip();
    greetings.extend(more);
    let replies = coordinator.greetings(&greetings).unwrap();
    let (olds, mut tags) = step(how, "join old", olds, &replies[..2], |s, r| s.join(r))?;
    let (news, more) = step(how, "join new", news, &replies[2..], |s, r| s.join(r))?;
    tags.extend(more);
    let replies = coordinator.joined(&tags).unwrap();
    let (_, dealings) = step(how, "deal", olds, &replies, |s, r| Ok(((), s.deal(ring, r)?)))?;
    let mut sent = tags.concat();
    dealings.iter().for_each(|dealing| sent.extend_from_slice(&dealing[..4 * 32]));
    let replies = coordinator.dealt(&dealings).unwrap();
    let (news, fresh) = step(how, "add", news, &replies, |s, r| s.add(ring, r))?;
    let fresh = coordinator.fresh(&fresh).unwrap();
    let (news, tags) = step(how, "weigh", news, &vec![fresh.clone(); 4], |s, r| s.weigh(r))?;
    sent.extend(tags.concat());
    let replies = coordinator.weighed(&tags).unwrap();
    let table = if fault.is_some_and(|fault| fault.2 == WrongTable) { &w.other } else { table };
    let (news, lists) = step(how, "list", news, &replies, |s, r| s.list(table, r))?;
    let replies = vec![coordinator.lists(&lists).unwrap().0; 4];
    let standing = if fault.is_some_and(|fault| fault.2 == BadTask) { &taken[..] } else { &[] };
    let store = |s: NewListed, r: &[u8]| s.store(ring, standing, r).map(|x| ((x.0, x.1), x.2));
    let (mut stored, tags) = step(how, "store", news, &replies, store)?;
    let replies = coordinator.stored(&tags.iter().map(|tags| tags.to_vec()).collect::<Vec<_>>()).unwrap();
    for ((share, kept), reply) in stored.iter_mut().zip(&replies) {
        let name = name(share);
        let sealed = probe.call("sealed", RECORD, || kept.sealed(&name));
        let loaded = probe.call("unseal", RECORD, || NewStored::unseal(&sealed, &name).unwrap());
        let (mut torn, mut number, mut old) =
            (kept.sealed(&name), name, KeyShare::decode(&w.dealt.shares[0].encode()).unwrap());
        (torn[0], number[128]) = (!torn[0], 9);
        let renumbered = kept.sealed(&number);
        let refused = [
            probe.call("unseal", RECORD, || NewStored::unseal(&sealed, &taken[0]).err()),
            probe.call("unseal", RECORD, || NewStored::unseal(&renumbered, &number).err()),
            probe.call("finish", STEP, || loaded.finish(&mut old, reply).err()),
            probe.call("unseal", RECORD, || NewStored::unseal(&torn, &name).err()),
            probe.call("finish", STEP, || loaded.finish(share, &reply[1..]).err()),
            probe.call("finish", STEP, || loaded.finish(share, &[1; 96]).err()),
        ];
        assert_eq!(refused, [BadTask, BadTask, BadTask, Malformed, Malformed, BadTag].map(Some));
        let bytes = probe.call("encode", 0, || kept.encode());
        probe.call("decode", 0, || drop(NewStored::decode(&bytes)));
        probe.call("finish", STEP, || loaded.finish(share, reply).unwrap());
        probe.call("drop", 0, || drop((loaded, sealed)));
    }
    probe.call("drop", 0, || drop(tags));
    Some(Seen { task, greetings, dealings, fresh, lists, tags: sent, stored })
}

/// The run with no fault, and one with each. A party that refuses has not seen each tag that it expects, so there the
/// tags are sought too.
fn each_run(w: &World, secrets: &mut Secrets, probe: fn(&Secrets) -> Probe) {
    let tags = run(w, probe(secrets), None).unwrap().tags;
    secrets.strings(&[&tags]);
    assert!(FAULTS.into_iter().all(|fault| run(w, probe(secrets), Some(fault)).is_none()));
}

/// These places of each limb.
fn cut(x: &[u32], from: usize, to: usize) -> Vec<u32> {
    x.chunks(x.len() / 6).flat_map(|limb| limb[from..to].to_vec()).collect()
}

/// The secrets of the run. Each is held against a message or a stored value, so that none is sought in vain.
fn secrets(w: &World) -> Secrets {
    let (seen, ring, mut out) = (run(w, Probe::Nothing, None).unwrap(), w.table.ring(), Secrets::default());
    let task = hash::reshare_task(&seen.task);
    let draw = |a: usize, purpose: &[u8], n, view, length| {
        hash::reshare_draw(&w.lasting[a], NUMBERS[a], &w.fresh[a], purpose, n, view, length)
    };
    let (mut capsules, mut nonces) = (HashMap::new(), Vec::new());
    for a in 0..6 {
        let mut greeting = draw(a, b"nonce", 0, &task, 64).to_vec();
        nonces.extend_from_slice(&greeting);
        for b in (0..6).filter(|&b| a != b && a.max(b) >= 2) {
            let coins = draw(a, b"capsule", NUMBERS[b], &task, 32);
            let key = kem_public_key(&w.hosts[b]);
            let (capsule, secret) =
                kem::encapsulate(kem::Set::MlKem1024, &key, coins[..].try_into().unwrap()).unwrap();
            greeting.extend_from_slice(&capsule);
            out.strings(&[&coins[..], &secret[..]]);
            capsules.insert((a, b), (capsule, secret));
        }
        assert_eq!(greeting, seen.greetings[a]);
        out.strings(&[&w.hosts[a][..], &w.fresh[a], &w.lasting[a]]);
    }
    let (id, mut keys) = (hash::reshare_id(&task, &SIGNERS, &nonces), HashMap::new());
    for (a, b) in (0..6).flat_map(|a| (a + 1..6).map(move |b| (a, b))).filter(|pair| pair.1 >= 2) {
        let (low, high) = (&capsules[&(a, b)], &capsules[&(b, a)]);
        let first = hash::pair_key_part(&low.1[..], NUMBERS[a], NUMBERS[b], &task, &low.0, &high.0);
        let second = hash::pair_key_part(&high.1[..], NUMBERS[b], NUMBERS[a], &task, &low.0, &high.0);
        let key: [u8; 32] = std::array::from_fn(|k| first[k] ^ second[k]);
        out.strings(&[&first, &second, &key]);
        keys.insert((a, b), key);
    }
    let stream = |j: usize, i: usize, name: &[u8]| -> Words {
        let limb =
            |l| hash::reshare_point(&keys[&(j, i)], &id, NUMBERS[j], NUMBERS[i], name, l, POINT, PRIMES[l]);
        Zeroizing::new((0..6).flat_map(|l| limb(l).to_vec()).map(|x| x as u32).collect())
    };
    let mut points = vec![vec![0u32; 6 * POINT]; 4];
    for j in 0..2 {
        let share = &w.dealt.shares[2 * j];
        let mut scaled = share.share().to_vec();
        ring.scale(&mut scaled, &lagrange(&SIGNERS, 0, share.party()));
        let bytes = draw(j, b"blinds", 0, &id, 16 * 27 * 40);
        let blinds: Vec<i128> = bytes.chunks(16 * 27).map(|x| weighted(x, 27, 542 << 61)).collect();
        let mut dealt = vec![stream(j, 2, b"point"), stream(j, 3, b"point")];
        for i in 4..6 {
            let (pad, size) = (stream(j, i, b"pad"), sharing::length(POINT));
            let mut value =
                sharing::read(&seen.dealings[j][32 * 4 + size * (i - 4)..][..size], POINT).unwrap();
            if j == 1 {
                // The sum on its way: the first value, and the second one under its pad.
                let mut sum = points[i - 2].clone();
                ring.add(&mut sum, &value);
                out.vectors(&[&sum]);
            }
            ring.subtract(&mut value, &pad);
            out.vectors(&[&pad]);
            dealt.push(value);
        }
        let at_zero = ring.combine(&dealt[..3], &[1, 2, 3].map(|a| lagrange(&[1, 2, 3], 0, a)));
        assert_eq!(cut(&at_zero, 0, DEGREE), scaled);
        let residues =
            PRIMES.iter().flat_map(|&p| blinds.iter().map(move |x| x.rem_euclid(p as i128) as u32));
        assert!(residues.eq(cut(&at_zero, DEGREE, POINT)));
        out.strings(&[&bytes[..], share.pair_keys()]);
        blinds.iter().for_each(|x| out.strings(&[&x.to_le_bytes()[..8]]));
        out.vectors(&[share.share(), &at_zero]);
        for i in 0..4 {
            out.vectors(&[&dealt[i]]);
            ring.add(&mut points[i], &dealt[i]);
        }
    }
    let weights = hash::reshare_weights(&id, &seen.fresh, 40 * 3 * DEGREE);
    for (i, (share, kept)) in seen.stored.iter().enumerate() {
        assert_eq!(cut(&points[i], 0, DEGREE), share.share());
        let (slots, mut phases) = (ring.from_residues(share.share()), Vec::new());
        for row in w.table.zero_rows() {
            let mut phase = ring.mul(&row.c1, &slots);
            out.vectors(&[&phase]);
            ring.add(&mut phase, &row.c0);
            phases.push(ring.residues(&phase, DEGREE));
            out.vectors(&[&phase, phases.last().unwrap()]);
        }
        let mut list = Vec::new();
        for (l, p) in PRIMES.into_iter().enumerate() {
            for weights in weights.chunks(3 * DEGREE) {
                let values = phases.iter().flat_map(|phase| &phase[l * DEGREE..(l + 1) * DEGREE]);
                let sum: i64 = values.zip(weights).map(|(&x, &y)| x as i64 * (y as i64 - 128)).sum();
                out.strings(&[&sum.to_le_bytes()]);
                list.push(sum.rem_euclid(p as i64) as u32);
            }
        }
        out.vectors(&[&points[i], &slots, &list]);
        ring.add(&mut list, &cut(&points[i], DEGREE, POINT));
        assert_eq!(*sharing::write(&list), seen.lists[i]);
        for j in 0..i {
            let key = hash::stored_pair_key(&keys[&(2 + j, 2 + i)], &id, j + 1, i + 1);
            assert_eq!(key, share.pair_keys()[32 * j..][..32]);
        }
        let record = hash::record(&sharing::write(share.share()), share.pair_keys());
        let coin_key = hash::reshare_coin_key(&w.lasting[2 + i], &share.group().handle, &record);
        assert_eq!(coin_key[..], share.coin_key()[..]);
        out.strings(&[&record[..], &coin_key[..], share.pair_keys(), &kept.encode()[66..]]);
    }
    out
}

#[test]
fn no_call_frees_a_secret_of_the_run() {
    let w = world();
    let mut secrets = secrets(&w);
    each_run(&w, &mut secrets, |x| Probe::Heap(x));
    // The controls: a string, and two values in each of the three forms.
    let x = &w.dealt.shares[0].share()[100..102];
    let wide = [x[0] as u64, x[1] as u64];
    assert_eq!(in_freed_heap(&secrets, || drop(black_box(w.fresh[5][9..17].to_vec()))).1, 1);
    assert_eq!(in_freed_heap(&secrets, || drop(black_box(x.to_vec()))).1, 1);
    assert_eq!(in_freed_heap(&secrets, || drop(black_box(wide.to_vec()))).1, 1);
    let packed = [&sharing::write(x)[..], &[9]].concat();
    assert_eq!(in_freed_heap(&secrets, || drop(black_box(packed))).1, 1);
}

#[test]
fn each_call_overwrites_its_frames_and_leaves_no_secret_on_the_stack() {
    let w = world();
    let mut secrets = secrets(&w);
    each_run(&w, &mut secrets, |x| Probe::Stack(x));
    // The controls: a copy near the caller, frames that reach below a wipe, and a wipe that is short or missing.
    let copy: [u8; 8] = w.fresh[5][9..17].try_into().unwrap();
    assert!(secrets.found(&dead(|| black_box(&mut [copy; 64]).len()).1) > 0);
    let (flat, deep) = (|| black_box(&mut [1u8; 64])[0], || black_box(&mut [1u8; STEP + 1024])[0]);
    assert!(overwritten(&dead(|| ct::wiping::<STEP, _>(flat)).1, STEP));
    assert!(!overwritten(&dead(|| ct::wiping::<STEP, _>(deep)).1, STEP));
    assert!(!overwritten(&dead(|| ct::wiping::<{ STEP - 2048 }, _>(flat)).1, STEP));
    assert!(!overwritten(&dead(flat).1, RECORD));
}
