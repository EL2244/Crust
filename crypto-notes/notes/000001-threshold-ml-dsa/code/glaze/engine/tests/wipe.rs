//! No block of the heap that a signer's session frees holds a pair key, a key of the channel, the session's secret, a
//! key of its draws or a value of a coin, at its end or after an abort. No block that a session holds has the own key.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

use glaze::draw::Draw;
use glaze::session::Coin;
use glaze_engine::{DESIGN, Pool, pads};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Engine, Lattice, Plain};
use moulin_mpc::hash::prf;
use moulin_mpc::labels;
use moulin_mpc::prep::CHECK_ROUNDS;
use moulin_mpc::session::Step;
use moulin_mpc::task::Task;

/// The address and the size of a block in use.
type Block = (usize, usize);

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static MARKS: RefCell<Marks> = const { RefCell::new(Marks(Vec::new(), Vec::new())) };
    static FOUND: Cell<usize> = const { Cell::new(0) };
    static COPY: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static LISTING: Cell<bool> = const { Cell::new(false) };
    static HELD: RefCell<Vec<Block>> = const { RefCell::new(Vec::new()) };
}

/// Sorted words of eight bytes, with a table of their first two bytes that speeds the search.
struct Marks(Vec<u64>, Vec<bool>);

impl Marks {
    fn new(mut words: Vec<u64>) -> Marks {
        let mut first = vec![false; 1 << 16];
        words.iter().for_each(|&w| first[w as u16 as usize] = true);
        words.sort();
        Marks(words, first)
    }

    /// The places in the list of the marks that stand in the bytes, at any offset.
    fn within(&self, bytes: &[u8]) -> impl Iterator<Item = usize> {
        let near = bytes.windows(8).filter(|w| self.1[w[0] as usize | (w[1] as usize) << 8]);
        near.filter_map(|w| self.0.binary_search(&u64::from_le_bytes(w.try_into().unwrap())).ok())
    }
}

/// An allocator that counts the blocks that it frees with a mark in them, copies them into room that a test has made,
/// and can list the blocks in use. A block that grows moves. It reads bytes that may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        listing(|held| held.push((block as usize, layout.size())));
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(Cell::get) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            FOUND.set(FOUND.get() + MARKS.with_borrow(|marks| marks.within(bytes).take(1).count()));
            COPY.with_borrow_mut(|copy| copy.extend(bytes.iter().take(copy.capacity() - copy.len())));
        }
        listing(|held| held.retain(|x| x.0 != block as usize));
        unsafe { System.dealloc(block, layout) }
    }
}

/// Changes the list of blocks in use, while one is kept.
fn listing(change: impl FnOnce(&mut Vec<Block>)) {
    if LISTING.try_with(|on| on.replace(false)) == Ok(true) {
        let _ = HELD.try_with(|held| change(&mut held.borrow_mut()));
        LISTING.set(true);
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Runs work of a signer with the watch on.
fn watched<T>(work: impl FnOnce() -> T) -> T {
    ON.set(true);
    let out = work();
    ON.set(false);
    out
}

/// The bytes of a block in use.
fn bytes<'a>(&(at, size): &Block) -> &'a [u8] {
    unsafe { std::slice::from_raw_parts(at as *const u8, size) }
}

/// The 23 values of each coin, as they lie in memory.
fn words(coins: &[Coin]) -> Vec<u64> {
    unsafe { std::slice::from_raw_parts(coins.as_ptr().cast(), size_of_val(coins) / 8) }.to_vec()
}

const ATTEMPTS: usize = 11;

/// Plays a session to its end and to an abort in each of the rounds that cuts names for the count of rounds. With
/// shares, the search takes E, mu, the MAC key and the MACs of mu_1 and mu_2 also in the form in which the engine holds
/// them.
fn leaves_nothing<E: Engine>(shares: bool, cuts: fn(usize) -> Vec<usize>) {
    let (group, keys) = common::cut(2, 4, ATTEMPTS, Seeds::Fixed("glaze-engine/wipe")).expect("a key");
    let (request, mut crs) = (common::request(&group, 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    // The pair key, the channel's key, the first signer's secret and fresh bytes, its own key and its hedged seed.
    let task = Pool::<E>::coordinator(&request).expect("a task").1;
    let mut key = vec![keys[0].pairs[1].to_vec(), vec![0; 32], vec![0; 64], vec![0; 64]];
    Draw::new("glaze/engine-pair", &[&keys[0].pairs[1]]).fill(&mut key[1]);
    key.extend([keys[0].pairs[0].to_vec(), vec![0; 64]]);
    Draw::new("glaze/hedge", &[&keys[0].pairs[0], &keys[0].group, &[0; 2], &[0], &task, &[5; 64]])
        .fill(&mut key[5]);
    let mut stream = Draw::new("glaze/engine-coins", &[&key[5], &task, &[0; 2]]);
    stream.fill(&mut key[2]);
    stream.fill(&mut key[3]);
    // The reply of round cut comes a byte too long to both signers, which ends their sessions. Before that reply, look
    // reads the blocks in use.
    let run = |cut: usize, look: &mut dyn FnMut(&[Block])| {
        LISTING.set(true);
        let (mut coordinator, task) = Pool::<E>::coordinator(&request).expect("a task");
        let start = |i: usize| Pool::<E>::party(&crs, &keys[i], &request, &task, &[5; 64]).expect("a start");
        let (mut parties, mut messages): (Vec<_>, Vec<_>) = watched(|| (0..2).map(start).unzip());
        let (mut round, mut made, mut nonces) = (0, Vec::new(), Vec::new());
        while made.is_empty() && round < cut {
            round += 1;
            (0..2).for_each(|i| coordinator.take(i, &messages[i]).expect("a message"));
            let turn = coordinator.close(&crs).expect("a turn");
            if round == 1 {
                nonces = turn.replies.to(0);
            }
            if round == cut {
                listing(|held| look(held));
            }
            for i in 0..2 {
                let mut reply = turn.replies.to(i);
                reply.resize(reply.len() + (round == cut) as usize, 0);
                match watched(|| parties[i].round(&crs, &reply)) {
                    Ok(Step::Send(message)) => messages[i] = message,
                    Ok(Step::Done(coins)) => made.push(coins),
                    _ => assert_eq!(round, cut),
                }
            }
        }
        watched(|| drop(parties));
        LISTING.set(false);
        HELD.take();
        (round, made, nonces)
    };
    // A first run gives the coins, since equal seeds give equal runs. The other signer's pads take a signer's own away.
    MARKS.set(Marks::new(Vec::new()));
    let (rounds, mut made, nonces) = run(usize::MAX, &mut |_| ());
    let (pool, sid) = (made[0].pool(), Task::read(DESIGN, &task).expect("a task").sid(&nonces));
    // The three keys that take the place of the secret once sid is fixed.
    for name in [&b"early"[..], b"dither", b"check"] {
        key.push(prf(&key[2], labels::COINS, &[&key[3], &sid, name]).bytes::<64>().to_vec());
    }
    let (padded, mut bare) = (common::read(&mut made), common::read(&mut made));
    for i in 0..2 {
        pads::pad(
            &mut bare[i],
            &pads::by_place(&keys[1 - i].pairs, &[0, 1], 1 - i),
            1 - i,
            &[0, 1],
            &pool,
            &sid,
        );
    }
    let mut kept: Vec<u64> = bare.iter().flat_map(|coins| words(coins)).collect();
    if shares {
        let values = |c: &Coin| [&[c.e][..], &c.mu, &c.key, &c.macs[1], &c.macs[2]].concat();
        kept.extend(bare.iter().flatten().flat_map(values).map(|x| x.to_u64()));
    }
    let eights = |s: &Vec<u8>| Vec::from_iter(s.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())));
    let (secrets, ended) = (key.iter().flat_map(eights), padded.iter().flat_map(|coins| words(coins)));
    MARKS.set(Marks::new(secrets.chain(ended).chain(kept.clone()).collect()));
    let made = run(usize::MAX, &mut |_| ()).1;
    assert_eq!((made.len(), FOUND.take()), (2, 0), "at the end");
    watched(|| drop(made));
    assert_eq!(FOUND.take(), 0, "when the coins are dropped");
    let (kept, mut seen) = (Marks::new(kept), std::collections::BTreeSet::new());
    for cut in cuts(rounds) {
        let mut look = |held: &[_]| seen.extend(held.iter().flat_map(|block| kept.within(bytes(block))));
        assert!(run(cut, &mut look).1.is_empty());
        assert_eq!(FOUND.take(), 0, "after an abort in round {cut}");
    }
    // Controls: the sessions held each value as it is before the pads, and the watch sees each secret and the coins.
    assert_eq!(seen.len(), kept.0.len());
    watched(|| drop(std::hint::black_box((key.concat(), key.clone(), words(&padded[0]), words(&bare[1])))));
    assert_eq!(FOUND.take(), 12);
}

/// The insecure engine sends the shares that it makes.
#[test]
fn a_session_leaves_no_secret_and_no_coin() {
    leaves_nothing::<Plain>(false, |rounds| (0..=rounds).collect());
}

#[test]
fn a_session_on_the_lattice_engine_leaves_no_secret_and_no_coin() {
    leaves_nothing::<Lattice>(true, |rounds| vec![2, rounds - CHECK_ROUNDS, rounds]);
}

/// Two starts differ in the seed and the keys, so that a public mask on a piece cancels, as in the state of a sponge.
#[test]
fn a_start_frees_no_piece_of_its_seed_or_keys_under_a_mask() {
    let (group, mut keys) = common::cut(2, 4, ATTEMPTS, Seeds::Fixed("glaze-engine/wipe")).expect("a key");
    let (request, mut crs) = (common::request(&group, 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let task = Pool::<Lattice>::coordinator(&request).expect("a task").1;
    MARKS.set(Marks::new(Vec::new()));
    let mut freed = |x: u64, control: bool| {
        let (seed, mut hedged) = (Seeds::Fixed("two").get::<64>("seed", 0, x), [0; 64]);
        keys[0].pairs = Vec::from_iter((0..2).map(|i| Seeds::Fixed("two").get("pair", i, x)));
        Draw::new("glaze/hedge", &[&keys[0].pairs[0], &keys[0].group, &[0; 2], &[0], &task, &seed])
            .fill(&mut hedged);
        COPY.set(Vec::with_capacity(1 << 22));
        watched(|| drop(Pool::<Lattice>::party(&crs, &keys[0], &request, &task, &seed).expect("a start")));
        if control {
            watched(|| drop(std::hint::black_box(Vec::from_iter(hedged[9..13].iter().map(|b| b ^ 0x5a)))));
        }
        ([&seed[..], &hedged, &keys[0].pairs.concat()].concat(), COPY.take())
    };
    let apart = |x: &[u8], y: &[u8]| Vec::from_iter(x.iter().zip(y).map(|p| p.0 ^ p.1));
    for control in [false, true] {
        let ((s, a), (t, b)) = (freed(1, control), freed(2, control));
        let (secrets, blocks) = (apart(&s, &t), apart(&a, &b));
        assert!(a.len() == b.len() && a.len() < 1 << 22);
        assert_eq!(blocks.windows(4).any(|w| secrets.windows(4).any(|v| v == w)), control);
    }
}

#[test]
fn a_session_holds_its_pair_keys_and_no_own_key() {
    let (group, keys) = common::cut(2, 4, ATTEMPTS, Seeds::Fixed("glaze-engine/wipe")).expect("a key");
    let (request, mut crs) = (common::request(&group, 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let task = Pool::<Plain>::coordinator(&request).expect("a task").1;
    for i in 0..2 {
        LISTING.set(true);
        let started = Pool::<Plain>::party(&crs, &keys[i], &request, &task, &[5; 64]).expect("a start");
        LISTING.set(false);
        let held = HELD.take();
        // A block counts if it holds any eight bytes of the key that begin at a multiple of eight.
        let holds = |x, key: &[u8; 32]| key.chunks(8).any(|c| bytes(x).windows(8).any(|w| w == c));
        let count = |key: &[u8; 32]| held.iter().filter(|x| holds(x, key)).count();
        assert_eq!([count(&keys[i].pairs[1 - i]), count(&keys[i].pairs[i])], [1, 0]);
        drop(started);
    }
}
