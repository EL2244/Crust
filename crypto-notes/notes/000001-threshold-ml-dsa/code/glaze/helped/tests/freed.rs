//! Boxes and lists whose values have unset bytes are overwritten whole before they are freed, in each form. An allocator
//! counts the freed blocks of the sizes that are sought. Each call also runs on a painted stack, and the allocator seeks
//! the paint in all blocks that go, which does not show bytes that frames of the same call left. Where a rig draws a seed
//! before the call, the top 4 KiB hold zeros. It reads bytes that may be unset, which lies outside the language's rules.
#![allow(unsafe_code)]
#[allow(dead_code)]
#[path = "common/ahead_rig.rs"]
mod ahead_rig;
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod dealt_support;

use ahead_rig::Step;
use common::{Source, rig};
use dealt_support::{CTX, MSG, Reply, Rig, SMALL, flipped, seven};
use glaze_helped::{coordinator, dealt, session};
use harness::seed::Seeds;
use pingo::engine::Coins;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

const PAINT: u8 = 0xa5;
/// The most paint in a row: the padding of small values, which is shorter than a word.
const MOST: usize = 7;
/// Bytes and alignment of a block.
type Size = (usize, usize);
const NONE: Size = (0, 0);
const LAB: usize = cfg!(feature = "lab") as usize;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    /// The sizes that are sought, each with the counts of freed blocks that are zero and that are not.
    static SOUGHT: Cell<[(Size, [usize; 2]); 3]> = const { Cell::new([(NONE, [0; 2]); 3]) };
    /// A size, and whether the dead frames were zero when a block of this size was taken.
    static TAKEN: Cell<(usize, Option<bool>)> = const { Cell::new((0, None)) };
    /// The bytes of all freed blocks.
    static BYTES: Cell<usize> = const { Cell::new(0) };
    /// The longest run of paint.
    static LONGEST: Cell<usize> = const { Cell::new(0) };
}

/// The allocator. A block starts as zeros, and one that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if ON.try_with(Cell::get) == Ok(true) && TAKEN.get().0 == layout.size() {
            TAKEN.set((layout.size(), Some(cleared())));
        }
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(Cell::get) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            let longest = bytes.split(|&b| b != PAINT).map(<[u8]>::len).max().unwrap_or(0);
            LONGEST.set(LONGEST.get().max(longest));
            BYTES.set(BYTES.get() + bytes.len());
            let mut all = SOUGHT.get();
            for one in all.iter_mut().filter(|one| one.0 == (layout.size(), layout.align())) {
                one.1[bytes.iter().any(|&b| b != 0) as usize] += 1;
            }
            SOUGHT.set(all);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// Runs a call on a painted stack, with the search on.
fn watched<T>(call: impl FnOnce() -> T) -> T {
    #[inline(never)]
    fn paint() {
        black_box(&mut [PAINT; 1 << 19]);
    }
    #[inline(never)]
    fn below<T>(call: impl FnOnce() -> T) -> T {
        call()
    }
    paint();
    ON.set(true);
    let out = below(call);
    ON.set(false);
    out
}

/// Drops pools with the list that holds them. The hooks of the feature lab have unset bytes, so there the list is not read.
fn dropped<T>(mut pools: Vec<T>) {
    watched(|| pools.clear());
    if LAB == 0 {
        watched(|| drop(pools));
    }
}

/// Whether the frames of the last call were overwritten. It skips 8 KiB, which later frames use.
#[inline(never)]
fn cleared() -> bool {
    let here = 0u8;
    let top = black_box(&here as *const u8 as usize);
    // SAFETY: the stack is larger than this span, which paint has touched, so each read is of mapped memory.
    (1 << 13..1 << 17).all(|i| unsafe { ((top - i) as *const u8).read_volatile() } == 0)
}

/// Runs a play on a large stack. It gives both counts for each size, and the longest run of paint.
fn search(sizes: [Size; 3], play: impl FnOnce() + Send) -> ([[usize; 2]; 3], usize) {
    let run = move || {
        SOUGHT.set(sizes.map(|size| (size, [0; 2])));
        play();
        (SOUGHT.get().map(|one| one.1), LONGEST.get())
    };
    let large = std::thread::Builder::new().stack_size(16 << 20);
    std::thread::scope(|s| large.spawn_scoped(s, run).unwrap().join().unwrap())
}

/// Asks that the play frees at least these counts of wiped blocks, no other block of these sizes, and little paint.
#[track_caller]
fn wipes(sizes: [Size; 3], least: [usize; 3], play: impl FnOnce() + Send) {
    let (counts, paint) = search(sizes, play);
    let fine = (0..3).all(|i| counts[i][0] >= least[i] && counts[i][1] == 0);
    assert!(fine && paint <= MOST, "{counts:?} {paint}");
}

#[test]
fn the_search_sees_a_plain_box() {
    let (counts, paint) = search([(264, 8), (96, 16), NONE], || {
        watched(|| {
            let mut empty: Option<[u64; 32]> = None;
            black_box(&mut empty);
            drop(black_box((
                Box::new(empty),
                Box::new([0u128; 6]),
                Box::new([1u128; 6]),
                Box::new([1u64; 12]),
            )));
        });
        assert!(!cleared());
    });
    assert!(counts == [[0, 1], [1, 1], [0, 0]] && paint >= 128, "{counts:?} {paint}");
}

/// With helpers ahead, a run that is watched from one step on. It stops before another step, at which all may refuse a
/// short request, and the pools are dropped.
fn ahead_until(coin: bool, from: Step, stop: Step, refused: bool) {
    let mut rig = ahead_rig::Rig::at(coin, from);
    while rig.step != stop {
        if rig.step == Step::Roots {
            rig.pools.iter_mut().for_each(|p| p.deal(rig.masked.clone()));
        }
        rig.sent = (0..rig.asks.len()).map(|p| watched(|| rig.ask(p)).unwrap()).collect();
        rig.relay();
    }
    for p in (0..rig.asks.len()).filter(|_| refused) {
        let short = rig.asks[p][..rig.asks[p].len() - 1].to_vec();
        watched(|| rig.call(stop, p, &short)).unwrap_err();
    }
    dropped(rig.pools);
}

/// The box of both engines, made anew in each round, the box of a pool that has passed them, and that of a proved block.
#[test]
fn with_helpers_ahead() {
    let (engines, passed, proved) = ((304 + 72 * LAB, 8), (472 + 8 * LAB, 8), (224 + 32 * LAB, 8));
    for (coin, refused) in [(false, false), (false, true), (true, false), (true, true)] {
        for (stop, rounds) in [(Step::Engines(3), 3), (Step::Engines(30), 30), (Step::Roots, 31)] {
            wipes([engines, NONE, NONE], [5 * rounds, 0, 0], || {
                ahead_until(coin, Step::Start, stop, refused)
            });
        }
        for stop in [Step::Toss, Step::Echo, Step::Ready, Step::Commit] {
            wipes([engines, passed, NONE], [5, 5, 0], || ahead_until(coin, Step::Roots, stop, refused));
        }
        let late: &[Step] = if coin { &[Step::Coin, Step::Second] } else { &[] };
        for &stop in late.iter().chain(&[Step::Open, Step::Answer, Step::Done]) {
            wipes([NONE, passed, proved], [0, 3, 3], || ahead_until(coin, Step::Commit, stop, refused));
        }
    }
}

/// The box of a proved block, after an answer, a refusal, a close and the drop of the pool.
#[test]
fn with_helpers_online() {
    let w = rig::ramp();
    w.script();
    for end in 0..4 {
        wipes([(360, 8), NONE, NONE], [2, 0, 0], || {
            let mut run = w.passing();
            for place in [0, 2] {
                (0..4).for_each(|step| drop(watched(|| run.step(place, step)).unwrap()));
                let request = run.request(place, 4);
                match end {
                    0 => assert!(watched(|| run.step_on(place, 4, &request)).is_ok()),
                    1 => assert!(watched(|| run.step_on(place, 4, &request[..request.len() - 1])).is_err()),
                    2 => watched(|| run.at(place).close(0)),
                    _ => watched(|| run.pools[place] = None),
                }
            }
        });
    }
}

/// One step at each place.
fn all(rig: &mut Rig, step: &dyn Fn(&mut Rig, usize) -> Reply) -> Vec<Vec<u8>> {
    (0..7).map(|i| watched(|| step(rig, i)).unwrap()).collect()
}

/// The box of a proved block, the box that Ready adds, and both lists of Answer, with a pair for each of four keepers.
/// A refusal at the last proof frees the first list alone.
#[test]
fn on_dealt_masks() {
    for (end, lists) in [14, 7, 0, 0].into_iter().enumerate() {
        wipes([(328, 8), (224, 16), (4 * 96, 16)], [7, 7, lists], || {
            let (mut rig, each) = Rig::before_ready(seven());
            all(&mut rig, &|r, i| r.pools[i].ready(&each[i]).map(|()| Vec::new()));
            let sent = all(&mut rig, &|r, i| r.commit(i, &[0, 0]));
            let block = rig.c.committed(0, &sent).unwrap();
            let (mut s, each) = rig.c.reveal(block, rig.approvers, CTX, MSG).unwrap();
            let sent = all(&mut rig, &|r, i| r.reveal(i, &each[i]));
            let request = rig.c.revealed(&mut s, &sent).unwrap();
            let sent = all(&mut rig, &|r, i| r.score(i, &request));
            let request = rig.c.scored(&mut s, &sent, 0).unwrap().unwrap().1;
            let sent = all(&mut rig, &|r, i| r.prove(i, &request));
            let each = rig.c.proved(&mut s, &sent).unwrap();
            for i in 0..7 {
                let (last, p) = (rig.in_answer(0, i, if i == 6 { 5 } else { 6 }).0, &mut rig.pools[i]);
                match end {
                    0 => assert!(watched(|| p.answer(&each[i])).is_ok()),
                    1 => assert!(watched(|| p.answer(&flipped(&each[i], last.start))).is_err()),
                    2 => watched(|| p.close(0)),
                    _ => {}
                }
            }
            dropped(rig.pools);
        });
    }
}

/// Keys, and pools on the engines up to Ready, with helpers online and on dealt masks.
#[test]
fn keys_and_pools_free_no_paint() {
    let w = rig::ramp();
    wipes([NONE; 3], [0; 3], || {
        for store in &w.stores {
            let key = watched(|| store.key(&[0, 1, 2, 3, 4], &[])).unwrap();
            watched(|| drop(key));
        }
        let (keys, layout) = (&w.keys, rig::LAYOUT);
        let (mut c, request) =
            coordinator::Coordinator::new(keys[0].group().clone(), keys[0].set(), &[], layout).unwrap();
        let name = |p: usize| session::Pool::name(keys[p].clone(), &request, layout, &[p as u8; 64]);
        let (mut pools, fresh): (Vec<_>, Vec<_>) = (0..5).map(|p| watched(|| name(p)).unwrap()).unzip();
        let list = c.named(&fresh).unwrap();
        let mut each = |step: &dyn Fn(usize, &mut session::Pool) -> Reply| -> Vec<_> {
            pools.iter_mut().enumerate().map(|(i, p)| watched(|| step(i, p)).unwrap()).collect()
        };
        let mut sent = each(&|_, p| p.start(&list));
        let last = loop {
            match c.coins(&sent).unwrap() {
                coordinator::After::Coins(m) => sent = each(&|_, p| p.coins(&m)),
                coordinator::After::Roots(m) => break m,
            }
        };
        let lists = c.rooted(&each(&|i, p| p.roots(&last[i], &[9; 32]))).unwrap();
        let toss = c.tossed(&each(&|i, p| p.toss(&lists[i]))).unwrap();
        each(&|_, p| p.ready(&toss).map(|()| Vec::new()));
        each(&|_, p| p.ahead(0).map(|()| Vec::new()));
        dropped(pools);
    });
    wipes([(224, 16), NONE, NONE], [7, 0, 0], || {
        let (mut rig, list) = Rig::named(seven(), SMALL, Seeds::Fixed("rig"));
        let mut sent = all(&mut rig, &|r, i| r.pools[i].start(&list));
        let last = loop {
            match rig.c.coins(&sent).unwrap() {
                dealt::coordinator::After::Coins(m) => {
                    sent = all(&mut rig, &|r, i| r.pools[i].coins(&m[i], &[i as u8; 32]))
                }
                dealt::coordinator::After::Roots(m) => break m,
            }
        };
        let sent = all(&mut rig, &|r, i| r.pools[i].roots(&last[i], &[9; 32], &[i as u8; 32]));
        let each = rig.c.rooted(&sent).unwrap();
        let sent = all(&mut rig, &|r, i| r.pools[i].toss(&each[i]));
        let list = rig.c.tossed(&sent).unwrap();
        let sent = all(&mut rig, &|r, i| r.link(i, &list));
        let each = rig.c.linked(&sent).unwrap();
        all(&mut rig, &|r, i| r.pools[i].ready(&each[i]).map(|()| Vec::new()));
        all(&mut rig, &|r, i| r.pools[i].ahead(0).map(|()| Vec::new()));
        dropped(rig.pools);
    });
}

/// A key is derived on lists of sponges, with 7 unset bytes each: 6 among five holders and 22 on dealt masks among seven.
/// The frames of the key check, which hold kappa, are overwritten before these lists are taken. A key on dealt masks holds
/// its tables of steering in a box.
#[test]
fn keys_free_their_lists_and_tables_wiped() {
    let (w, sponge) = (rig::ramp(), size_of::<mldsa::keccak::Xof>());
    let (stores, tables) = (dealt_support::stores(7), size_of::<glaze::steer::Table>());
    wipes([(6 * sponge, 8), (22 * sponge, 8), (tables, 8)], [5, 7, 7], || {
        for store in &w.stores {
            TAKEN.set((6 * sponge, None));
            assert!(watched(|| store.key(&[0, 1, 2, 3, 4], &[])).is_ok() && TAKEN.get().1 == Some(true));
        }
        for store in &stores {
            TAKEN.set((22 * sponge, None));
            let key = watched(|| store.dealt_key().map(std::sync::Arc::new));
            assert!(key.is_ok() && TAKEN.get().1 == Some(true));
            watched(|| drop(key));
        }
    });
    assert_eq!(
        size_of::<glaze_helped::pieces::Laws>(),
        4 * size_of::<usize>(),
        "no room of an absent sampler"
    );
}

/// Pools and the engine on dealt masks hold their stages in boxes, so a move copies no room of a larger stage.
#[test]
#[cfg(not(feature = "lab"))]
fn no_value_has_the_room_of_a_larger_stage() {
    let sizes = [
        size_of::<session::Pool>(),
        size_of::<dealt::session::Pool>(),
        size_of::<glaze_helped::ahead::Pool>(),
    ];
    assert_eq!(sizes, [4, 4, 11].map(|words| words * size_of::<usize>()));
    assert_eq!(size_of::<dealt::engine::Engine>(), 32 * size_of::<usize>() + 64);
}

/// The box of a stage goes with its pool or engine.
#[test]
fn stages_are_freed_wiped() {
    let w = rig::ramp();
    wipes([(344 + 8 * LAB, 8), NONE, NONE], [10, 0, 0], || {
        dropped(w.tossed(&|_, _| {}).1);
        dropped(w.passing().run.pools);
    });
    for step in [Step::Start, Step::Engines(9), Step::Toss, Step::Echo, Step::Ready, Step::Prove] {
        wipes([(56, 8), NONE, NONE], [5, 0, 0], || dropped(ahead_rig::Rig::at(true, step).pools));
    }
    wipes([(384 + 8 * LAB, 8), NONE, NONE], [14, 0, 0], || {
        dropped(Rig::named(seven(), SMALL, Seeds::Fixed("rig")).0.pools);
        dropped(Rig::passing(seven()).pools);
    });
    for rounds in [0, 9, 27] {
        wipes([(184, 8), NONE, NONE], [7, 0, 0], || {
            let (mut rig, list) = Rig::named(seven(), SMALL, Seeds::Fixed("rig"));
            let mut sent = rig.each(|_, p| p.start(&list)).unwrap();
            for _ in 0..rounds {
                let dealt::coordinator::After::Coins(m) = rig.c.coins(&sent).unwrap() else {
                    panic!("too many")
                };
                sent = rig.each(|i, p| p.coins(&m[i], &[i as u8; 32])).unwrap();
            }
            dropped(rig.pools);
        });
    }
}

/// In each form a ready pool counts the bytes that its drop frees, boxes and heads of lists among them.
#[test]
fn a_pool_counts_its_bytes() {
    fn kept<T>(pool: T) -> usize {
        BYTES.set(size_of::<T>());
        watched(|| drop(pool));
        BYTES.get()
    }
    search([NONE; 3], || {
        let online = rig::ramp().passing().run.pools.swap_remove(0).unwrap();
        assert_eq!(online.stored(), kept(online));
        for layout in [SMALL, pingo::engine::Layout { blocks: 9, attempts: 3 }] {
            let (mut rig, sent) =
                Rig::roots(seven(), layout, Seeds::Fixed("rig"), Source::Middle(0), &|_, _| {});
            rig.finish(&sent);
            rig.pools.into_iter().for_each(|dealt| assert_eq!(dealt.stored(), kept(dealt)));
        }
        for (coin, series, blocks, attempts) in
            [(true, 2, 2, 2), (false, 2, 2, 2), (true, 5, 3, 1), (false, 3, 5, 3)]
        {
            let shape = glaze_helped::ahead::Shape { coin, series, blocks, attempts };
            let mut rig = ahead_rig::Rig::on(ahead_rig::small(), shape, Seeds::Fixed("rig"));
            rig.until(Step::Commit).unwrap();
            let signers = rig.pools.into_iter().filter(|ahead| ahead.stored() > 0);
            assert_eq!(signers.map(|ahead| assert_eq!(ahead.stored(), kept(ahead))).count(), 3);
        }
    });
}

/// Roots on dealt coins overwrites its frames, as the other steps do.
#[test]
fn dealt_coins_clear_the_stack() {
    wipes([NONE; 3], [0; 3], || {
        let (keys, layout) = (&rig::ramp().keys, rig::LAYOUT);
        let (mut c, request) =
            coordinator::Coordinator::new(keys[0].group().clone(), keys[0].set(), &[], layout).unwrap();
        let name = |p: usize| session::Pool::name(keys[p].clone(), &request, layout, &[p as u8; 64]).unwrap();
        let (mut pools, fresh): (Vec<_>, Vec<_>) = (0..5).map(name).unzip();
        pools[0].start_dealt(&c.named(&fresh).unwrap()).unwrap();
        let coins = Coins { masked: vec![0; layout.count()], digest: [0; 64] };
        assert!(watched(|| pools[0].coins_dealt(coins, &[9; 32])).is_ok() && cleared(), "online");
        let (mut rig, list) = Rig::named(seven(), SMALL, Seeds::Fixed("rig"));
        let passed = common::dealt::deal_coins(&rig.group, SMALL, Source::Middle(0), &[7; 32]).remove(0);
        rig.pools[0].start_dealt(&list).unwrap();
        assert!(
            watched(|| rig.pools[0].coins_dealt(passed, &[9; 32], &[8; 32])).is_ok() && cleared(),
            "dealt"
        );
    });
}
