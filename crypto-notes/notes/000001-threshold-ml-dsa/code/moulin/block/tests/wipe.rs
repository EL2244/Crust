//! No block of the heap that a signer's calls free, offline or online, holds a sought secret, and the keys of its
//! coins and its copy of the stored share leave the live heap at their last use.
#![allow(unsafe_code)]
mod common;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use common::unaided::{Group, keygen, lucky};
use harness::Meter;
use harness::seed::Seeds;
use moulin_block::suite::Ten;
use moulin_block::{BLOCKS, Block, Tables, read_task};
use moulin_core::field::{Fp, Fq};
use moulin_core::hash::watch::{Call, calls};
use moulin_core::pack::read_values;
use moulin_mpc::hash::encode;
use moulin_unaided::engine::Plain;
use moulin_unaided::{Crs, Prepared, Step, formatted};

const NAMES: [&str; 13 + READ.len()] = [
    "coin secret",
    "fresh bytes",
    "early",
    "dither",
    "check",
    "share mod P",
    "share mod q",
    "pair key",
    "key share",
    "y",
    "mask",
    "key of a row",
    "shares of slots",
    "sign",
    "unreduced sum",
    "short sum",
    "long sum",
    "entry",
    "correlation",
    "mixed value",
    "key less masks",
    "pad of a nonce",
    "first dither",
    "second dither",
    "scaled nonce",
    "transform of y",
    "share of w",
    "w less masks",
];

/// The buffers of the two maps and of the loading, which hold the last values above. Each has the round whose message
/// its call forms, its size, and its number among the blocks of this size in that call.
const READ: [[usize; 3]; 15] = [
    [4, 8 * 95_654, 4],
    [4, 8 * 53, 3],
    [4, 8 * 28_164, 1],
    [4, 8 * 28_164, 2],
    [5, 8 * 28_164, 1],
    [5, 8 * 65_536, 1],
    [5, 8 * 28_160, 1],
    [17, LOADING, 1],
    [17, 8 * 28_160, 1],
    [17, 8 * 1_280, 1],
    [17, 8 * 1_536, 1],
    [17, 8 * 2_816, 1],
    [17, 4 * 1_280, 3],
    [17, 4 * 1_536, 1],
    [17, 8 * 768, 2],
];

/// The size of the loading, which is padded in place and so counts as it first began.
const LOADING: usize = 8 * (5_895 + 768 * 10);

/// The count of blocks that have met a line of READ, its buffer while it lives, and the bytes with which it last began.
type Head = (usize, *mut u8, [u8; 16]);

/// The sizes of the blocks that are followed while they live: keys of coins, and the two parts of a stored share.
const FOLLOWED: [usize; 3] = [64, 8 * 5_895, 4 * 1_280];

thread_local! {
    static SOUGHT: Cell<[[u8; 16]; NAMES.len()]> = const { Cell::new([[0; 16]; NAMES.len()]) };
    static ON: Cell<bool> = const { Cell::new(false) };
    static FOUND: Cell<u32> = const { Cell::new(0) };
    static ROUND: Cell<usize> = const { Cell::new(0) };
    static HEADS: Cell<[Head; READ.len()]> = const { Cell::new([(0, std::ptr::null_mut(), [0; 16]); READ.len()]) };
    static LIVE: [Cell<*mut u8>; 512] = const { [const { Cell::new(std::ptr::null_mut()) }; 512] };
}

/// The sought values that these bytes hold, one bit each.
fn holds(bytes: &[u8]) -> u32 {
    let found = |sought: &[u8; 16]| bytes.windows(16).any(|w| w[0] == sought[0] && w == sought);
    SOUGHT.get().iter().enumerate().fold(0, |bits, (k, sought)| bits | (found(sought) as u32) << k)
}

/// Puts new in the first place of the list of live blocks that holds old.
fn note(old: *mut u8, new: *mut u8) {
    let _ = LIVE.try_with(|live| live.iter().find(|place| place.get() == old).map(|place| place.set(new)));
}

/// Notes how the buffers of READ begin, at each call of the allocator, unless they are not yet filled or are wiped. The
/// block has just come if it has a size, and else it is about to go.
fn read(block: *mut u8, size: Option<usize>) {
    let Ok(round @ 1..) = ROUND.try_with(Cell::get) else { return };
    let mut heads = HEADS.get();
    for (line, (count, buffer, head)) in READ.iter().zip(&mut heads) {
        if !buffer.is_null() {
            let now = unsafe { buffer.cast::<[u8; 16]>().read() };
            let padded = line[1] == LOADING && *head != [0; 16];
            *head = if padded || now[..8] == [0; 8] || now[8..] == [0; 8] { *head } else { now };
        }
        if size == Some(line[1]) && round == line[0] {
            *count += 1;
            *buffer = if *count == line[2] { block } else { *buffer };
        } else if size.is_none() && *buffer == block {
            *buffer = std::ptr::null_mut();
        }
    }
    HEADS.set(heads);
}

/// An allocator that searches each block before it frees it. A block that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        read(block, Some(layout.size()));
        if FOLLOWED.contains(&layout.size()) && ON.try_with(Cell::get) == Ok(true) {
            note(std::ptr::null_mut(), block);
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        read(block, None);
        if FOLLOWED.contains(&layout.size()) {
            note(block, std::ptr::null_mut());
        }
        if ON.try_with(Cell::get) == Ok(true) {
            FOUND.set(FOUND.get() | holds(unsafe { std::slice::from_raw_parts(block, layout.size()) }));
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

fn searched<T>(on: bool, work: impl FnOnce() -> T) -> T {
    ON.set(on);
    let out = work();
    ON.set(false);
    out
}

fn named(bits: u32) -> Vec<&'static str> {
    (0..NAMES.len()).filter(|k| bits >> k & 1 == 1).map(|k| NAMES[k]).collect()
}

/// The sought values with which followed blocks begin now.
fn live() -> u32 {
    let begun = |place: &Cell<*mut u8>| match place.get() {
        block if block.is_null() => 0,
        block => holds(unsafe { std::slice::from_raw_parts(block, 16) }),
    };
    LIVE.with(|live| {
        assert!(live[live.len() - 1].get().is_null(), "the list has room");
        live.iter().fold(0, |bits, place| bits | begun(place))
    })
}

/// What a small block at parties 1 and 2 leaves.
struct Made {
    coordinator: Prepared,
    signers: Vec<Prepared>,
    /// The calls of hash functions of party 2, its message of round 1, and the values that live after it has formed
    /// the message of each round.
    called: Vec<Call>,
    upload: Vec<u8>,
    lives: Vec<u32>,
}

/// With search, the calls of party 2 are searched, and else its buffers of READ are read.
fn block(tables: &Tables<Ten>, group: &Group, search: bool) -> Made {
    type Small = Block<Plain, Ten>;
    let (mut coordinator, task) = Small::coordinator(tables, &group.committee, &group.key, &[1, 2]).unwrap();
    let start =
        |i: usize| Small::party(tables, &group.identities[i], &group.shares[i], &task, [7 + i as u8; 64]);
    let (mut parties, mut messages): (Vec<_>, Vec<_>) =
        (0..2).map(|i| searched(search && i == 1, || start(i).unwrap())).unzip();
    let (mut signers, mut called, mut upload, mut lives) = (Vec::new(), Vec::new(), Vec::new(), vec![live()]);
    loop {
        (0..2).for_each(|i| coordinator.take(i, &messages[i]).unwrap());
        let turn = coordinator.close(tables).unwrap();
        for i in 0..2 {
            let (party, reply) = (&mut parties[i], turn.replies.to(i));
            let step = if search {
                searched(i == 1, || party.round(tables, &reply))
            } else {
                ROUND.set(i * lives.len());
                let (step, own) = calls(|_| false, || party.round(tables, &reply));
                ROUND.set(0);
                called.extend(own.into_iter().filter(|_| i == 1));
                step
            };
            match step.unwrap() {
                Step::Send(message) => messages[i] = message,
                Step::Done(prepared) => signers.push(prepared),
                _ => panic!("a signer speaks in each round of a block"),
            }
        }
        if upload.is_empty() {
            upload = messages[1].clone();
        }
        lives.push(live());
        if let Some(coordinator) = turn.done {
            return Made { coordinator, signers, called, upload, lives };
        }
    }
}

#[test]
fn a_signer_frees_no_secret_and_erases_each_key_at_its_last_use() {
    let (mut crs, seeds) = (Crs::new(), Seeds::Fixed("wipe 2"));
    let group = lucky(|n| keygen::<Plain>(&mut Meter::new(3), &mut crs, (2, 3), BLOCKS, seeds, n)).unwrap();
    let mut tables = Tables::new(crs);
    tables.prepare(&group.committee, &group.key, &[1, 2]).unwrap();
    // A twin of the block tells what to seek.
    let Made { signers, called, upload, .. } = block(&tables, &group, false);
    let twin = &signers[1];
    let cut = |bytes: &[u8]| -> [u8; 16] { bytes[..16].try_into().unwrap() };
    let key = |step: &[u8]| {
        cut(&called.iter().find(|call| call.label == "u/draw" && call.parts[1] == step).unwrap().parts[0])
    };
    let mod_p = |x: [Fp; 2]| cut(&x.map(|x| x.value().to_le_bytes()).concat());
    let mod_q = |x: &[Fq]| cut(&Vec::from_iter(x[..4].iter().flat_map(|x| x.value().to_le_bytes())));
    let (share, attempt) = (&group.shares[1], twin.attempts()[twin.left()[0] as usize].as_ref().unwrap());
    let (test, row) = (&attempt.rows.test, attempt.rows.test.key(0).0);
    // The plain engine sends its shares of all slots after three commitments. A mask and its neighbour in that order.
    let slots = read_values::<Fp>(&upload[3 * 128..]);
    let at = slots.iter().position(|&x| x == test.mask(0, 0)).unwrap();
    let known = [
        cut(group.identities[1].coin_secret()),
        [8; 16],
        key(b"engine"),
        key(b"dither"),
        key(b"check-rnd"),
        mod_p([share.mod_p()[0], share.mod_p()[1]]),
        mod_q(share.mod_q()),
        cut(share.pair_keys()),
        mod_q(twin.key_share()),
        mod_q(&attempt.y),
        mod_p([test.mask(0, 0), test.mask(0, 1)]),
        mod_p([row[0], row[1]]),
        mod_p([slots[at], slots[at + 1]]),
    ];
    let (heads, mut sought) = (HEADS.get(), [[0; 16]; NAMES.len()]);
    assert!(
        heads.iter().all(|(_, buffer, head)| buffer.is_null() && *head != [0; 16]),
        "each buffer came and went"
    );
    sought
        .iter_mut()
        .zip(known.into_iter().chain(heads.map(|head| head.2)))
        .for_each(|(to, from)| *to = from);
    SOUGHT.set(sought);
    // The control: plain copies are found.
    let masks = vec![test.mask(0, 0), test.mask(0, 1)];
    let copies = (share.mod_p().to_vec(), attempt.y.to_vec(), masks, vec![row], slots);
    searched(true, || drop(copies));
    assert_eq!(named(FOUND.take()), ["share mod P", "y", "mask", "key of a row", "shares of slots"]);

    let Made { mut coordinator, mut signers, lives, .. } = block(&tables, &group, true);
    assert_eq!(named(FOUND.take()), [""; 0], "in the block");
    // One request on all attempts but the last, through its four rounds.
    let (left, message) = (coordinator.left(), formatted(b"", b"message").unwrap());
    let (mut request, bytes) = coordinator.request(&left[..left.len() - 1], &message).unwrap();
    let sharing = group.shares[0].key_file();
    let (mut parties, mut messages): (Vec<_>, Vec<_>) =
        (0..2).map(|i| searched(i == 1, || signers[i].sign(&sharing, &bytes, &message).unwrap())).unzip();
    for round in 1..4 {
        assert_eq!(named(FOUND.take()), [""; 0], "in online round {round}");
        (0..2).for_each(|i| request.take(i, &messages[i]).unwrap());
        let turn = request.close(&coordinator).unwrap();
        for i in 0..2 {
            let reply = turn.replies.to(i);
            match searched(i == 1, || parties[i].round(&signers[i], &reply).unwrap()) {
                Step::Send(next) | Step::Last(next) => messages[i] = next,
                _ => panic!("a signer speaks in each online round"),
            }
        }
    }
    let (party, kept) = (parties.pop(), signers.pop());
    searched(true, || drop(party));
    assert_eq!(named(FOUND.take()), [""; 0], "in online round 4");
    (0..2).for_each(|i| request.take(i, &messages[i]).unwrap());
    assert!(!request.close(&coordinator).unwrap().done.unwrap().is_empty(), "the request signs");
    searched(true, || drop(kept));
    assert_eq!(named(FOUND.take()), [""; 0], "at the end of the block");
    // The rounds after whose messages each of the first seven values lives. Round 13 sends the first message of the final
    // check, round 17 the loading, and round 18 the commitment to the check share.
    let rounds = |k: usize| Vec::from_iter((0..lives.len()).filter(|&r| lives[r] >> k & 1 == 1));
    for (k, due) in [0..1, 0..1, 1..13, 1..17, 1..18, 0..17, 0..17].into_iter().enumerate() {
        assert_eq!(rounds(k), Vec::from_iter(due), "{}", NAMES[k]);
    }
}

/// A task above the bound on length is refused before a part of it is copied. A short one is copied first.
#[test]
fn a_long_task_is_refused_before_it_is_copied() {
    let copied = |length: usize| {
        let task = encode(&[&vec![7; length], &[5], &[238], &[1; 64], &[0], &[2; 64]]).to_vec();
        SOUGHT.set([[7; 16]; NAMES.len()]);
        assert!(searched(true, || read_task(&task)).is_err());
        FOUND.take() != 0
    };
    assert!(copied(64) && !copied(1 << 16));
}
