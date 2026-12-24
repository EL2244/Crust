//! No block of the heap that a pool on dealt masks frees holds a word of 8 bytes that looks random, unless the word is
//! public. The search needs no marks. It does not see small values, such as bits or kappa, which dealt_wipes.rs marks.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod dealt_support;

use common::{Source, approval, dealt};
use dealt_support::{CTX, MSG, Messages, Reply, Rig, SMALL, flipped, seven};
use glaze_helped::Abort;
use glaze_helped::dealt::coordinator::{After, Coordinator};
use glaze_helped::dealt::engine::levels;
use glaze_helped::dealt::session::Pool;
use glaze_helped::dealt::{attempt, link, names, relation};
use glaze_helped::key::dealt::Key;
use harness::seed::Seeds;
use pingo::engine::Coins;
use pingo::tree;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::hint::black_box;
use std::ops::Range;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, OnceLock};

/// The number of the coordinator beside the seven signers.
const OPEN: usize = 7;
type Place = (&'static str, usize, usize);

/// For each word, who freed it, and the step, size and offset at which it showed first.
type Seen = HashMap<u64, (u8, Place)>;

/// The spans of 64 MiB in which any thread has had a block.
static SPANS: [AtomicU64; 4096] = [const { AtomicU64::new(0) }; 4096];

/// Whether the span of an address is listed. It is added on request.
fn listed(address: u64, add: bool) -> bool {
    let span = (address >> 26) + 1;
    let cells = (0..SPANS.len()).map(|i| &SPANS[(span as usize + i) % SPANS.len()]);
    let mut found =
        cells.map(|c| c.compare_exchange(0, span * add as u64, Relaxed, Relaxed).unwrap_or_else(|x| x));
    found.find(|&x| x == 0 || x == span) == Some(span)
}

thread_local! {
    static WHO: Cell<Option<(usize, &'static str)>> = const { Cell::new(None) };
    static SEEN: RefCell<Option<Seen>> = const { RefCell::new(None) };
}

/// Whether four bytes or more are neither 0 nor 255.
fn rich(w: u64) -> bool {
    w.to_le_bytes().iter().filter(|&&b| b != 0 && b != 255).count() >= 4
}

fn note(who: usize, step: &'static str, bytes: &[u8]) {
    SEEN.with_borrow_mut(|seen| {
        let seen = seen.get_or_insert_default();
        for (i, w) in bytes.as_chunks().0.iter().enumerate() {
            let w = u64::from_le_bytes(*w);
            if rich(w) {
                seen.entry(w).or_insert((0, (step, bytes.len(), 8 * i))).0 |= 1 << who;
            }
        }
    });
}

/// An allocator that notes the words of each block that it frees. A block that grows moves. It reads bytes that may be
/// unset, which lies outside the language's rules.
struct Note;

unsafe impl GlobalAlloc for Note {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        listed(block as u64, true);
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Ok(Some((who, step))) = WHO.try_with(Cell::take) {
            note(who, step, unsafe { std::slice::from_raw_parts(block, layout.size()) });
            WHO.set(Some((who, step)));
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static NOTE: Note = Note;

fn by<T>(who: usize, step: &'static str, work: impl FnOnce() -> T) -> T {
    WHO.set(Some((who, step)));
    let out = work();
    WHO.set(None);
    out
}

/// A run with all that was sent in it.
struct Play {
    rig: Rig,
    sent: Messages,
}

impl Play {
    /// One step at each place.
    fn all(&mut self, step: &'static str, call: impl Fn(usize, &mut Pool) -> Reply) -> Option<Messages> {
        let each = self.rig.pools.iter_mut().enumerate();
        let out: Vec<Reply> = each.map(|(i, p)| by(i, step, || call(i, p))).collect();
        self.sent.extend(out.iter().flatten().cloned());
        out.into_iter().collect::<Result<_, _>>().ok()
    }

    /// A move of the coordinator.
    fn open<T>(&mut self, work: impl FnOnce(&mut Rig) -> T) -> T {
        by(OPEN, "coordinator", || work(&mut self.rig))
    }

    fn keep(&mut self, m: &[Vec<u8>]) {
        self.sent.extend(m.iter().cloned());
    }

    fn fresh(&self, what: &str, b: usize) -> Vec<[u8; 32]> {
        (0..7).map(|i| self.rig.seeds.get(what, i, b as u64)).collect()
    }

    /// What a signer may show before it is sent: the listings of its blocks, with their trees, and its leaves.
    fn early(&mut self) {
        let (pid, layout) = (self.rig.pid(), self.rig.layout);
        for (i, b) in (0..7).flat_map(|i| (0..layout.blocks).map(move |b| (i, b))) {
            let deal = names::block_deal(&self.rig.group, &pid, b, i);
            let (made, name) = (deal.make(self.rig.keys[i].groups()), pingo::names::input(&pid, &[b, i]));
            let parts = by(OPEN, "parts", || deal.parts(&made.listing).unwrap().1);
            let seed = self.rig.draws(i, b, 3, &self.rig.seeds.get("roots", i, 0)).key();
            let mut four = self.rig.draws(i, b, 4, &seed);
            let leaf = |k| {
                let masked = relation::masked_leaf(&attempt::fix(&mut four), &made.zero);
                names::leaf(&name, k, &four.key(), &masked)
            };
            let leaves: Vec<_> = (0..layout.attempts).map(leaf).collect();
            self.keep(&parts);
            self.keep(&[
                made.listing.clone(),
                made.root.to_vec(),
                tree::build(&name, &leaves).concat(),
                name,
            ]);
        }
    }

    /// What the toss gives for each signer and attempt of a block, or the matrices of the first attempt.
    fn twists(&mut self, b: usize, matrix: bool) {
        for (i, k) in (0..7).flat_map(|i| (0..2 - matrix as usize).map(move |k| (i, k))) {
            let shifts = self.open(|r| {
                let twist = attempt::twist(r.c.names()[2], b, k, i);
                drop(matrix.then(|| twist.matrix()));
                twist.shifts
            });
            self.keep(&[shifts.map(u32::to_le_bytes).concat()]);
        }
    }

    /// Drops each pool where it lies, and gives what was freed and sent.
    fn end(mut self) -> (Seen, Messages) {
        let pools = &mut self.rig.pools;
        (0..7).rev().for_each(|i| by(i, "drop", || pools.truncate(i)));
        let (at, each) = (pools.as_ptr().cast::<u8>(), size_of::<Pool>());
        // The hooks of the feature lab have unset bytes, so there the list is not read.
        let read = if cfg!(feature = "lab") { 0 } else { 7 };
        (0..read)
            .for_each(|i| note(i, "pool", unsafe { std::slice::from_raw_parts(at.add(i * each), each) }));
        drop(std::mem::take(pools));
        by(OPEN, "coordinator", || drop(self.rig));
        (SEEN.take().unwrap(), self.sent)
    }
}

type World = (&'static [Arc<Key>], Seeds);

fn named((keys, seeds): World, layout: glaze_helped::Layout) -> (Play, Vec<u8>) {
    let (rig, list) = Rig::named(keys, layout, seeds);
    let request = Coordinator::new(rig.group.clone(), layout).unwrap().1;
    for (i, key) in keys.iter().enumerate() {
        let fresh = seeds.get("name", i, 0);
        by(i, "name", || drop(Pool::name(key.clone(), &request, layout, &fresh).unwrap()));
    }
    let sent = vec![list.clone(), rig.group.kid.to_vec(), rig.pid().to_vec()];
    (Play { rig, sent }, list)
}

/// A change of a request or reply on its way to a place. None holds it back.
type Change<'a> = &'a dyn Fn(&Rig, usize, &[u8]) -> Option<Vec<u8>>;

/// The engine, to a refusal or to the messages of Roots, with a change in one round.
fn engine(p: &mut Play, list: &[u8], at: usize, change: Change) -> Option<Messages> {
    let (notes, roots, openings) = (p.fresh("note", 0), p.fresh("roots", 0), p.fresh("opening", 0));
    let mut sent = p.all("start", |_, x| x.start(list))?;
    for round in 1.. {
        let (After::Coins(mut m) | After::Roots(mut m)) = p.open(|r| r.c.coins(&sent).unwrap());
        p.keep(&m);
        if round == at {
            m = (0..7).map(|i| change(&p.rig, i, &m[i]).unwrap()).collect();
            p.keep(&m);
        }
        if p.rig.pools[0].roots_due() {
            p.early();
            return p.all("roots", |i, x| x.roots(&m[i], &roots[i], &openings[i]));
        }
        sent = p.all("coins", |i, x| x.coins(&m[i], &notes[i]))?;
    }
    None
}

/// Roots on dealt coins.
fn rooted(p: &mut Play, list: &[u8]) -> Messages {
    let coins = dealt::deal_coins(&p.rig.group, SMALL, Source::Middle(0), &p.rig.seeds.get("coins", 0, 0));
    p.rig.c.coins_dealt(Coins { masked: coins[0].coins.masked.clone(), digest: [0; 64] });
    let (roots, openings, coins) = (p.fresh("roots", 0), p.fresh("opening", 0), RefCell::new(coins));
    p.early();
    let plant = |i: usize, x: &mut Pool| {
        x.start_dealt(list)?;
        let own = coins.borrow_mut().remove(0);
        x.coins_dealt(own, &roots[i], &openings[i])
    };
    p.all("roots", plant).unwrap()
}

/// The steps from Toss on, up to a number of them, with a change in the last. It gives the count of refusals there.
fn steps(p: &mut Play, roots: Messages, count: usize, change: Change) -> usize {
    let (at, refused) = (Cell::new(0), Cell::new(0));
    let step = |p: &mut Play, name, each: Messages, call: &dyn Fn(usize, &mut Pool, &[u8]) -> Reply| {
        at.set(at.get() + 1);
        let mut each: Vec<_> = (0..7).map(|i| Some(each[i % each.len()].clone())).collect();
        p.sent.extend(each.iter().flatten().cloned());
        if at.get() == count {
            each = (0..7).map(|i| change(&p.rig, i, each[i].as_ref().unwrap())).collect();
            p.sent.extend(each.iter().flatten().cloned());
        }
        let one = |i: usize, x: &mut Pool| each[i].as_ref().map_or(Ok(Vec::new()), |m| call(i, x, m));
        let counted = |i, x: &mut Pool| one(i, x).inspect_err(|_| refused.set(refused.get() + 1));
        p.all(name, counted).filter(|_| at.get() < count)
    };
    let mut run = || {
        let each = p.open(|r| r.c.rooted(&roots).unwrap());
        let sent = step(p, "toss", each, &|_, x, m| x.toss(m))?;
        let (list, fresh) = (p.open(|r| r.c.tossed(&sent).unwrap()), p.fresh("link", 0));
        let sent = step(p, "link", vec![list], &|i, x, m| x.link(m, &fresh[i]))?;
        let each = p.open(|r| r.c.linked(&sent).unwrap());
        step(p, "ready", each, &|_, x, m| x.ready(m).map(|()| Vec::new()))?;
        p.all("ahead", |i, x| {
            if i % 2 == 1 { x.ahead(0).and(x.ahead(1)).map(|()| Vec::new()) } else { Ok(Vec::new()) }
        });
        let (g, approvers, set) = (p.rig.group.clone(), p.rig.approvers, [0, 1, 2, 3, 4, 5, 6]);
        for b in 0..2 {
            let (request, fresh) = (p.rig.c.commit(b), p.fresh("commit", b));
            p.twists(b, false);
            let sent = step(p, "commit", vec![request], &|i, x, m| x.commit(m, &fresh[i]))?;
            let (mut s, each) =
                p.open(|r| r.c.reveal(r.c.committed(b, &sent).unwrap(), approvers, CTX, MSG).unwrap());
            let given: Vec<_> = (0..7).map(|i| approval(&g, &set, i, CTX, MSG)).collect();
            let reveal = |i: usize, x: &mut Pool, m: &[u8]| {
                if (approvers >> i) & 1 == 1 { x.approve(m, &given[i]) } else { x.help(m) }
            };
            let sent = step(p, "reveal", each, &reveal)?;
            let (request, fresh) = (p.open(|r| r.c.revealed(&mut s, &sent).unwrap()), p.fresh("score", 0));
            let sent = step(p, "score", vec![request], &|i, x, m| x.score(m, &fresh[i]))?;
            let request = p.open(|r| r.c.scored(&mut s, &sent, 0).unwrap().unwrap().1);
            let fresh = p.fresh("prove", 0);
            p.twists(b, true);
            let sent = step(p, "prove", vec![request], &|i, x, m| x.prove(m, &fresh[i]))?;
            let each = p.open(|r| r.c.proved(&mut s, &sent).unwrap());
            let sent = step(p, "answer", each, &|_, x, m| x.answer(m))?;
            assert!(p.open(|r| r.end(s, &sent).all()));
        }
        Some(())
    };
    run();
    refused.get()
}

/// Other keys and seeds. A word that a signer frees under both is a constant.
fn other() -> World {
    static KEYS: OnceLock<Vec<Arc<Key>>> = OnceLock::new();
    (KEYS.get_or_init(|| dealt::dealt(&dealt::plan(7, 10, 2), Seeds::Fixed("other"))), Seeds::Fixed("again"))
}

fn first() -> World {
    (seven(), Seeds::Fixed("wipes"))
}

/// The first places of words that are not public, one for each step and size of a block. A word is public if it was
/// sent, whole or before zeros, if the coordinator or more signers than share a key freed it, if it is a constant or if
/// it is an address.
fn shut((seen, sent): (Seen, Messages), fixed: &Seen) -> Vec<Place> {
    let near = |w: u64, at: u64| (w >> 26).abs_diff(at >> 26) < 2;
    let (stack, code, mut left) = (&raw const seen as u64, &raw const NOTE as u64, HashMap::new());
    for (&w, &(who, place)) in &seen {
        let address = listed(w, false) || near(w, stack) || near(w, code);
        if who >> OPEN == 0 && who.count_ones() <= 3 && !address && !fixed.contains_key(&w) {
            left.insert(w, place);
        }
    }
    for m in sent {
        for w in [&m[..], &[0; 7]].concat().windows(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())) {
            (0..5).for_each(|cut| _ = left.remove(&(w << (8 * cut) >> (8 * cut))));
        }
    }
    let mut out: Vec<Place> = left.into_values().collect();
    out.sort();
    out.dedup_by_key(|p| (p.0, p.1));
    out
}

const HONEST: Change = &|_, _, m| Some(m.to_vec());

/// The engine and a pool up to Ready, and a short or false reply in the first four rounds and from the last round of
/// the circuit on. With 48 attempts the words of a wire are long enough to count.
#[test]
fn the_engine() {
    let play = |w, at, change: Change| {
        let (mut p, list) = named(w, glaze_helped::Layout { blocks: 1, attempts: 48 });
        let passed = engine(&mut p, &list, at, change).map(|roots| steps(&mut p, roots, 3, HONEST));
        assert_eq!(passed, (at == 0).then_some(0), "round {at}");
        p.end()
    };
    let fixed = play(other(), 0, HONEST).0;
    assert_eq!(shut(play(first(), 0, HONEST), &fixed), []);
    let last = 28 + levels(&seven()[0].group().d.row, glaze_helped::Layout { blocks: 1, attempts: 48 }).len();
    for at in (1..5).chain(26..last + 1) {
        let macs = [1, 3, 4, last - 1, last].contains(&at);
        let short: Change = &|_, _, m| Some(m[1..].to_vec());
        let other: Change = &|_, _, m| Some(flipped(m, if macs { m.len() - 1 } else { 0 }));
        for change in [short, other] {
            assert_eq!(shut(play(first(), at, change), &fixed), [], "round {at}");
        }
    }
}

/// The request with a change in the last part of a deal that the place reads.
fn last_part(m: &[u8], i: usize, span: impl Fn(usize) -> Range<usize>) -> Vec<u8> {
    let part = (0..7).rev().filter(|&p| p != i).map(span).find(|part| !part.is_empty()).unwrap();
    flipped(m, part.end - 1)
}

/// A pool on dealt coins up to a number of steps. Some signers close their blocks before all pools are dropped.
fn pool(w: World, count: usize, change: Change, more: &dyn Fn(&Rig)) -> (usize, (Seen, Messages)) {
    let (mut p, list) = named(w, SMALL);
    let roots = rooted(&mut p, &list);
    let refused = steps(&mut p, roots, count, change);
    for i in [2, 3] {
        by(i, "close", || (0..2).for_each(|b| p.rig.pools[i].close(b)));
    }
    more(&p.rig);
    (refused, p.end())
}

/// Two blocks that sign, and pools that stop at each step: with no request, a short one or one that fails a test.
#[test]
fn a_pool() {
    let fixed = pool(other(), 14, HONEST, &|_| {}).1.0;
    assert_eq!(shut(pool(first(), 14, HONEST, &|_| {}).1, &fixed), []);
    for count in 1..10 {
        // The weights of a proof count as public once its checkers have formed them.
        let some = |i| count == 2 || count == 7 || [1, 2, 5].contains(&i);
        let held: Change = &|_, i, m| (!some(i)).then(|| m.to_vec());
        let short: Change = &|_, i, m| Some(m[..m.len() - some(i) as usize].to_vec());
        let late: Change = &|r, i, m| {
            Some(match count {
                1 if some(i) => last_part(m, i, |p| r.in_toss(i, p).1),
                3 if some(i) => last_part(m, i, |p| r.in_ready(i, p).1),
                8 if some(i) => last_part(m, i, |p| r.in_answer(0, i, p).1),
                2 | 6 => flipped(m, m.len() - 1),
                _ => m.to_vec(),
            })
        };
        let tested = [1, 2, 3, 6, 8].contains(&count);
        for (n, change) in [held, short, late].into_iter().enumerate().take(2 + tested as usize) {
            let (refused, end) = pool(first(), count, change, &|_| {});
            assert!((refused >= 3) == (n > 0), "step {count}");
            assert_eq!(shut(end, &fixed), [], "step {count}, change {n}");
        }
    }
}

/// A link on a long vector, whose draws of rows all fail.
#[test]
fn draws_that_run_out() {
    let play = |w: World| {
        let (p, _) = named(w, SMALL);
        let (pid, mut draw) = (p.rig.pid(), p.rig.draws(1, 0, 9, &[0; 32]));
        let made = names::link_deal(&p.rig.group, &pid, SMALL, 1).make(w.0[1].groups());
        let st = link::Statement { tr: &pid, party: 1, root: &made.root, pool: &[] };
        let out = by(1, "link", || link::prove(st, &[1 << 40; 128], &[1; 186], &made.zero, &mut draw));
        assert_eq!(out, Err(Abort::Own));
        p.end()
    };
    assert_eq!(shut(play(first()), &play(other()).0), []);
}

/// Control: the search sees masks that one signer frees, and a key that all members of a group free.
#[test]
fn the_search_sees_a_copy() {
    let fixed = pool(other(), 1, HONEST, &|_| {}).1.0;
    let copies = |r: &Rig| {
        let made = names::block_deal(&r.group, &r.pid(), 0, 1).make(r.keys[1].groups());
        by(1, "masks", || drop(black_box(made.zero[..1].to_vec())));
        for i in 0..3 {
            by(i, "key", || drop(black_box(r.keys[i].groups().seed(0b111).to_vec())));
        }
    };
    assert_eq!(shut(pool(first(), 1, HONEST, &copies).1, &fixed), [("key", 32, 0), ("masks", 16, 0)]);
}
