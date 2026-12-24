//! The blocks that the dealer, a holder and key generation free hold none of some chosen words of their fresh bytes,
//! keys, points and items.
#![allow(unsafe_code)]
mod common;

use common::{World, recorded};
use frazil_large::coordinator::Turn;
use frazil_large::items::Order;
use frazil_large::key::{GROUP_BYTES, Share};
use frazil_large::keygen::{Host, Keygen};
use frazil_large::profile::Profile;
use frazil_large::view::Name;
use frazil_large::{Approval, Party, batch, dealer};
use harness::{Meter, seed::Seeds};
use large_engine::hash;
use large_engine::keys::Request;
use large_engine::relay::Relay;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};

const SEEDS: Seeds = Seeds::Run(4);
static SOUGHT: [AtomicU64; 64] = [const { AtomicU64::new(0) }; 64];
static COUNT: AtomicUsize = AtomicUsize::new(0);
thread_local! {
    /// The finds of this thread, while it seeks.
    static FOUND: Cell<Option<usize>> = const { Cell::new(None) };
}

/// It counts the sought words in freed blocks, at any offset. A block that grows is freed like any other.
struct Seeking;
unsafe impl GlobalAlloc for Seeking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        if let Ok(Some(found)) = FOUND.try_with(Cell::get) {
            let (block, sought) =
                (unsafe { std::slice::from_raw_parts(at, layout.size()) }, &SOUGHT[..COUNT.load(SeqCst)]);
            let more = block.windows(8).filter(|w| sought.iter().any(|x| x.load(SeqCst) == word(w))).count();
            FOUND.set(Some(found + more));
        }
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static HEAP: Seeking = Seeking;

fn word(b: &[u8]) -> u64 {
    u64::from_le_bytes(b[..8].try_into().unwrap())
}

fn two(x: &[u32]) -> u64 {
    x[0] as u64 | (x[1] as u64) << 32
}

/// How many of these words a call frees. A control frees one of them first.
fn freed(words: &[u64], call: impl FnOnce()) -> usize {
    assert!(words.len() <= SOUGHT.len() && words.iter().all(|w| *w >> 16 != 0));
    words.iter().zip(&SOUGHT).for_each(|(w, to)| to.store(*w, SeqCst));
    COUNT.store(words.len(), SeqCst);
    FOUND.set(Some(0));
    drop(std::hint::black_box(vec![words[words.len() - 1]]));
    call();
    FOUND.take().unwrap() - 1
}

/// Words of a share, as points and as stored bytes.
fn of_share(share: &Share) -> Vec<u64> {
    let (x, b) = (share.points(), share.encode());
    let stored = [GROUP_BYTES + 1, GROUP_BYTES + 33, GROUP_BYTES + 97, b.len() - 4000, b.len() - 8];
    let (ring, turns) = (&x.ring.data, &x.turns.data);
    let points = [two(ring), two(&ring[ring.len() - 2..]), x.gamma.data[5], two(turns), two(&turns[1278..])];
    stored.iter().map(|at| word(&b[*at..])).chain(points).collect()
}

/// Words of the layer keys and items of a party.
fn of_party(x: &Party, names: &[Name]) -> Vec<u64> {
    let (share, layer) = x.secrets();
    let mut out = of_share(share);
    out.extend(layer.iter().filter(|k| **k != [0; 32]).map(|k| word(k)));
    for name in names {
        out.extend(x.attempt(name).map(|a| [two(&a.u), two(&a.mu), a.blinds[1].0[0]]).into_iter().flatten());
        out.extend(x.kit(name).map(|k| [k.rho[1], k.cover[2], k.bits[3]]).into_iter().flatten());
    }
    out
}

/// One test, since the sought words are shared.
#[test]
fn calls_free_no_secret() {
    let row = Profile::row(5, 7, 2).unwrap();
    for p in [row, row.chained().with_absent()] {
        stores(&p);
        signing(&p);
    }
    key_generation(&row);
}

fn stores(p: &Profile) {
    let (keys, kems) = recorded(&mut Meter::new(7), p, SEEDS);
    let deal = |run: u64| dealer::deal(p, &keys[0].terms(), &keys[0].name(), &SEEDS.get("deal", 0, run));
    let (run, fresh) = ((0..).find(|run| deal(*run).is_ok()).unwrap(), SEEDS.get::<32>("own", 0, 0));
    let strings = deal(run).unwrap();
    let take = || dealer::take((p, &kems, &keys[3], &[3; 64]), &[], &strings[3], &fresh).unwrap();
    let (share, pairs) = (take(), keys[3].encode());
    let mut words = of_share(&share);
    words.extend([word(&fresh), word(&pairs[132..]), word(&pairs[pairs.len() - 72..])]);
    words.push(word(&hash::digest("frazil-large/stored", &[&pairs])));
    let dealt =
        [word(&SEEDS.get::<64>("deal", 0, run)), word(&strings[0][GROUP_BYTES + 1..]), words[2], words[5]];
    assert_eq!(freed(&dealt, || drop(deal(run))), 0);
    assert_eq!(freed(&words, || drop(take())), 0);
    let stored = share.encode();
    assert_eq!(freed(&words, || drop(share.encode())), 0);
    assert_eq!(freed(&words, || assert!(Share::decode(&stored).unwrap().fits(&keys[3]))), 0);
    let mut torn = stored.clone();
    let end = torn.len();
    torn[end - 3..].fill(255);
    assert_eq!(freed(&words, || assert!(Share::decode(&torn).is_err())), 0);
    assert_eq!(freed(&words, || drop(Party::new(share, keys[3].clone()).unwrap())), 0);
}

fn signing(p: &Profile) {
    let (mut w, m) = (World::dealt(&mut Meter::new(7), p, SEEDS).small(8, 8), &mut Meter::new(7));
    w.short = true;
    w.coordinator.reschedule(1 + p.chain as usize, 1).unwrap();
    if p.absent {
        w.load(m).unwrap();
    }
    let mut names = Vec::new();
    for (number, kits) in [(8, true), (9, false)] {
        let (order, asks, held) =
            (Order { kits, count: 8, short: !kits }, w.coordinator.ask(), of_party(&w.parties[0], &names));
        let all = |w: &mut World, fresh: &[u8], call: &dyn Fn(usize, &mut Party) -> Vec<u8>| {
            let (mut out, words) = (vec![Vec::new(); 7], [&held[..], &[word(fresh)]].concat());
            assert_eq!(freed(&words, || out[0] = call(0, &mut w.parties[0])), 0);
            (1..7).for_each(|j| out[j] = call(j, &mut w.parties[j]));
            out
        };
        let salt = |j: usize, x: &mut Party| x.salt(&SEEDS.get("s", j, number), &asks[j]).unwrap();
        let salts = all(&mut w, &SEEDS.get::<64>("s", 0, number), &salt);
        let request = w.coordinator.request(&order, &salts).unwrap();
        let named = Request::decode(&request, 7).unwrap();
        let mut relay = Relay::new(batch::plan(p, &order).unwrap(), &named).unwrap();
        let join = |j: usize, x: &mut Party| x.join(&SEEDS.get("j", j, number), &request).unwrap();
        let (mut sent, mut last) = (all(&mut w, &SEEDS.get::<32>("j", 0, number), &join), false);
        while !last {
            let replies;
            (replies, last) = w.coordinator.batch(&sent).unwrap();
            relay.round(&sent).unwrap();
            let step = |j: usize, x: &mut Party| x.step(&SEEDS.get("t", j, number), &replies[j]).unwrap();
            sent = all(&mut w, &SEEDS.get::<48>("t", 0, number), &step);
        }
        let shown = w.coordinator.committed(&sent).unwrap();
        w.parties.iter_mut().filter(|_| !kits).for_each(|x| x.take(&shown).unwrap());
        names.extend([0, 1, 7].map(|index| Name { batch: relay.digest(), index }));
    }
    let (ids, group, words) = (w.signers(0), w.parties[0].group().clone(), of_party(&w.parties[0], &names));
    assert!(words.len() > 30);
    let mut turn = w.coordinator.begin(&ids, b"", b"m").unwrap();
    while let Turn::List(entries) | Turn::Step(entries) = &turn {
        let list = matches!(turn, Turn::List(_));
        let answer = |j: usize, x: &mut Party| {
            x.sign(Approval::new(&group, &ids, b"", b"m").filter(|_| list), &entries[j]).unwrap()
        };
        let mut answers = vec![Vec::new(); 5];
        assert_eq!(freed(&words, || answers[0] = answer(0, &mut w.parties[0])), 0);
        (1..5).for_each(|j| answers[j] = answer(j, &mut w.parties[j]));
        turn = w.coordinator.round(&answers).unwrap();
    }
    let mut party = w.parties.swap_remove(0);
    assert_eq!(freed(&words, || party.discard()), 0);
    assert_eq!(freed(&words, || drop(party)), 0);
}

/// A second run on the same bytes seeks the share of the first.
fn key_generation(p: &Profile) {
    let (keys, kems) = recorded(&mut Meter::new(7), p, SEEDS);
    let play = |run: u64, sought: &[u64]| {
        let start = |j: usize| Keygen::new(p, &kems, &keys[j], &SEEDS.get("a", j, run)).unwrap();
        assert_eq!(freed(&[sought, &[word(&SEEDS.get::<64>("a", 0, run))]].concat(), || drop(start(0))), 0);
        let (mut all, mut sent): (Vec<_>, Vec<_>) = (0..7).map(start).unzip();
        let mut host = Host::new(p, &keys[0].name()).unwrap();
        for r in run << 16.. {
            let replies = host.round(&sent).ok()?;
            if all[0].waits_for_end() {
                let (last, mut share) = (all.swap_remove(0), None);
                let end = || share = last.finish(&keys[0], &[], &replies[0], &SEEDS.get("c", 0, run)).ok();
                assert_eq!(freed(sought, end), 0);
                return share;
            }
            let (words, mut first) = ([sought, &[word(&SEEDS.get::<64>("b", 0, r))]].concat(), None);
            let mut step = |j: usize| all[j].step(&keys[j], &replies[j], &SEEDS.get("b", j, r)).ok();
            assert_eq!(freed(&words, || first = step(0)), 0);
            sent = [first].into_iter().chain((1..7).map(step)).collect::<Option<_>>()?;
        }
        None
    };
    let pairs =
        [word(&keys[0].encode()[164..]), word(&hash::digest("frazil-large/stored", &[&keys[0].encode()]))];
    let (run, share) = (0..8).find_map(|run| Some((run, play(run, &pairs)?))).unwrap();
    assert!(play(run, &[&pairs[..], &of_share(&share)].concat()).is_some());
}
