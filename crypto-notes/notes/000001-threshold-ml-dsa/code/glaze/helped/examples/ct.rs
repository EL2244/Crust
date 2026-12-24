//! One run for the check of secrets (code/ct.sh) on each kind of key: key generation, a pool on the engine and blocks
//! until one signs, with helpers that are active and idle, on a Gaussian ramp and on a stock triangle at 3 of 5. On teams
//! the key and the coins come from a trusted dealer, to save time, and approvers stand outside the signer set. Both
//! forms with helpers ahead follow on a ramp, and the form on dealt masks among seven holders, on a small row that no
//! proof lists. Each part then plays refusals, most by one changed message. KEY=ramp, stock, teams, ahead or dealt runs
//! one part. KEY=faults with CT_FEATURES=lab plays refusals after a fault of the signer itself. The harness marks
//! each seed secret, so keys, coins and each call's fresh bytes are secret, and it opens each message that a party
//! sends.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, Source, Task, ahead, dealt, keys};
use glaze_helped::ahead::Shape;
use glaze_helped::key::{Key, Outside, Store};
use glaze_helped::keygen::{self, KeyGen};
use glaze_helped::rows::{Kind, Plan, find};
use glaze_helped::{Abort, Layout};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use std::cell::Cell;
use std::rc::Rc;
use std::sync::Arc;

const SEEDS: Seeds = Seeds::Fixed("ct");
const ONE: Layout = Layout { blocks: 1, attempts: 1 };

/// One changed message: its step, the party, whether the party sends it, the byte (from the end if it is negative),
/// and how the run ends. It ends at a step that refuses, or with no signature.
type Lie = (usize, usize, bool, isize, &'static str);
const TO: bool = false;
const FROM: bool = true;
/// The message loses its last byte.
const CUT: isize = isize::MAX;
/// The step Commit, which runs before the steps of a block that count from 0.
const COMMIT: usize = usize::MAX;
const SHUT: &str = "no signature";

/// In key generation at 3 of 5.
const KEYS: [Lie; 8] = [
    (1, 0, TO, 10, "Refused"),
    (1, 0, TO, 330, "Test"),
    (1, 0, TO, -1, "Test"),
    (2, 0, TO, 70, "Test"),
    (2, 0, TO, -1, "Test"),
    (3, 0, TO, 0, "Refused"),
    (4, 0, TO, 70, "Test"),
    (5, 0, TO, 0, "Test"),
];
/// With helpers online: in a pool on the engine, in one on dealt coins, and in blocks, where the active signers count
/// first.
const ENGINE: [Lie; 5] = [
    (0, 1, TO, 0, "name Refused"),
    (1, 1, TO, 40, "start Refused"),
    (10, 1, TO, CUT, "coins Malformed"),
    (2, 1, FROM, 0, "roots Test"),
    (29, 4, TO, 0, "roots Test"),
];
const POOL: [Lie; 2] = [(3, 1, TO, CUT, "toss Malformed"), (4, 1, TO, 0, "ready Test")];
const BLOCKS: [Lie; 14] = [
    (2, 1, FROM, -70, SHUT),
    (3, 0, TO, 55, "answer Refused"),
    (1, 0, TO, 2, "score Test"),
    (COMMIT, 0, TO, 0, "commit Refused"),
    (0, 0, TO, 2, "reveal Refused"),
    (0, 1, TO, 100, "reveal Refused"),
    (0, 3, TO, CUT, "reveal Malformed"),
    (0, 3, FROM, 0, SHUT),
    (1, 1, FROM, 0, "prove Refused"),
    (3, 0, TO, 70, "answer Test"),
    (2, 1, FROM, -751, SHUT),
    (3, 0, TO, 4, "answer Refused"),
    (3, 3, TO, 53, "answer Refused"),
    (3, 0, TO, CUT, "answer Malformed"),
];
/// Toward and from an approver outside the signer set.
const OUTSIDE: [Lie; 2] = [(0, 22, TO, 4, "reveal Refused"), (0, 22, FROM, 0, SHUT)];
/// With helpers ahead, in the plain form and under the secret coin. The parties 0 and 4 help.
const AHEAD_POOLS: [&[Lie]; 2] = [
    &[(1, 4, FROM, 0, "roots Test"), (33, 4, TO, 0, "echo Test"), (33, 4, FROM, 0, "ready Test")],
    &[(2, 2, FROM, 0, "engines Test"), (2, 2, FROM, 8, "roots Test"), (20, 4, TO, CUT, "engines Malformed")],
];
const AHEAD_BLOCKS: [&[Lie]; 2] = [
    &[
        (COMMIT, 1, TO, 0, "commit Refused"),
        (0, 2, TO, 70, "reveal Refused"),
        (1, 1, TO, 2, "score Test"),
        (1, 2, FROM, 0, "prove Refused"),
        (3, 1, TO, 70, "open Test"),
        (2, 2, FROM, -70, SHUT),
        (3, 1, TO, 4, "open Refused"),
        (3, 2, FROM, 0, SHUT),
        (4, 1, TO, CUT, "answer Malformed"),
    ],
    &[
        (3, 1, TO, 70, "coin Test"),
        (2, 2, FROM, -70, SHUT),
        (3, 1, TO, 4, "coin Refused"),
        (3, 2, FROM, 0, SHUT),
        (4, 1, TO, CUT, "second Malformed"),
        (4, 2, FROM, 0, SHUT),
        (5, 1, TO, CUT, "open Malformed"),
    ],
];
/// On dealt masks, in the same three stages.
const DEALT_ENGINE: [Lie; 5] = [
    (1, 1, FROM, -70, "coins Test"),
    (1, 1, FROM, 0, "coins Test"),
    (4, 1, FROM, -1, "coins Test"),
    (6, 6, TO, 0, "coins Test"),
    (6, 1, FROM, 0, "roots Test"),
];
const DEALT_POOL: [Lie; 3] =
    [(2, 1, FROM, 70, "toss Test"), (3, 1, FROM, 0, "link Test"), (4, 1, FROM, 0, "ready Test")];
const DEALT_BLOCKS: [Lie; 10] = [
    (COMMIT, 0, TO, 0, "commit Refused"),
    (0, 0, TO, 2, "reveal Refused"),
    (0, 1, TO, 100, "reveal Refused"),
    (1, 0, TO, 2, "score Test"),
    (1, 1, FROM, 0, "prove Refused"),
    (3, 0, TO, 70, "answer Test"),
    (3, 1, TO, -70, "answer Test"),
    (2, 1, FROM, 2808, SHUT),
    (3, 0, TO, 4, "answer Refused"),
    (3, 0, TO, 55, "answer Refused"),
];

/// Runs work while the message is changed, and tests how it ends. To save time the parties after one that gets a changed
/// message get none, so a change that shows only in a later step goes to the last party.
fn play(meter: &mut Meter, phase: Phase, lie: Lie, work: impl FnOnce(&mut Meter) -> String) {
    let (step, party, from, at, end) = lie;
    let place = if step == COMMIT { (Phase::Offline, 0) } else { (phase, step) };
    let changed = Rc::new(Cell::new(false));
    let mark = changed.clone();
    meter.tamper(move |hop, mut m| {
        let (here, len) = (((hop.phase, hop.step), hop.from_party) == (place, from), m.len());
        if here && hop.party == party {
            if at == CUT {
                m.truncate(len - 1)
            } else {
                m[at.rem_euclid(len as isize) as usize] ^= 16
            }
            mark.set(true);
        } else if here && from == TO && mark.get() {
            return None;
        }
        Some(m)
    });
    assert_eq!((work(meter).as_str(), changed.get()), (end, true), "{lie:?}");
    meter.tamper(|_, m| Some(m));
}

fn kind(why: &str) -> &str {
    why.trim_start_matches("Aborted(").trim_end_matches(')')
}

fn end<T>(run: Result<Option<T>, Fail>) -> String {
    match run {
        Ok(None) => SHUT.into(),
        Err(Fail::Party(step, _, why)) => format!("{step} {}", kind(&why)),
        _ => "no refusal".into(),
    }
}

/// A store with other seeds, chosen so that its rest fails the key check.
fn unfit(store: &Store, number: u64) -> Store {
    let seeds = (0..store.held().0.len()).flat_map(|m| SEEDS.get::<32>("other", m, number));
    Store::dealt(store.group().clone(), store.party(), seeds.collect()).expect("a store")
}

/// Refusals in key generation and at a load. A rest fails the key check in the run with the number unfit.
fn refused_keys(plan: &Plan, made: &keys::Made, lies: &[Lie], unfit: u64) {
    let failed = keys::make(&mut Meter::new(5), plan, SEEDS, unfit).err();
    assert_eq!(failed.as_deref(), Some("Aborted(Own)"));
    for &lie in lies {
        let make =
            |m: &mut Meter| keys::make(m, plan, SEEDS, 0).err().map_or("a key".into(), |e| kind(&e).into());
        play(&mut Meter::new(5), Phase::Keygen, lie, make);
    }
    let (text, kid, mut disk) =
        (&made.description, &made.group.kid, zeroize::Zeroizing::new(made.disks[1].clone()));
    let seed = SEEDS.get("party", 0, 0);
    let foreign = KeyGen::start(&seed, &keygen::digest(text), 1, text, &SEEDS.get("run", 1, 0));
    assert_eq!(foreign.err(), Some(Abort::Refused));
    assert_eq!(keygen::load(text, (kid, 0), &disk, &made.certificate).err(), Some(Abort::Refused));
    let at = disk.len() - 40;
    disk[at] ^= 1;
    assert_eq!(keygen::load(text, (kid, 1), &disk, &made.certificate).err(), Some(Abort::Test));
}

/// Refusals with helpers online.
fn refused_online(own: &[Arc<Key>], task: Task, [engine, pool, blocks]: [&[Lie]; 3]) {
    let (n, order) = (task.stores.len(), own[0].order());
    for (lies, source) in [(engine, Source::Engine), (pool, Source::Middle(0))] {
        for &(step, place, from, at, ends) in lies {
            let make = |m: &mut Meter| end(common::pool(m, own, ONE, source, SEEDS, 9, &|_, _| {}).map(Some));
            play(&mut Meter::new(n), Phase::Offline, (step, order[place], from, at, ends), make);
        }
    }
    let (mut meter, layout) = (Meter::new(n), Layout { blocks: blocks.len(), attempts: 1 });
    let mut run =
        common::pool(&mut meter, own, layout, Source::Middle(0), SEEDS, 10, &|_, _| {}).expect("a pool");
    let foreign = common::approval(&run.group, &run.set, order[1], task.ctx, task.msg);
    let first = run.pools[order[0]].as_mut().expect("a signer");
    assert_eq!(first.approve(&[0, 0], &foreign), Err(Abort::Refused));
    let foreign =
        Outside { did: run.group.did, kid: run.group.kid, party: 1, ctx: Vec::new(), message: Vec::new() };
    assert_eq!(task.stores[0].approve(&[2, 0, 0, 0, 0, 0, 0, 0], &foreign), Err(Abort::Refused));
    for (b, &(step, number, from, at, ends)) in blocks.iter().enumerate() {
        let mut places = run.coordinator.actives(b);
        places.extend((0..order.len()).filter(|p| !run.coordinator.actives(b).contains(p)));
        let party = places.get(number).map_or(number, |&p| order[p]);
        run.ahead = b.is_multiple_of(2);
        let block = |m: &mut Meter| end(run.block(m, task, &mut Vec::new()));
        play(&mut meter, Phase::Online, (step, party, from, at, ends), block);
    }
}

/// Refusals with helpers ahead.
fn refused_ahead(own: &[Arc<Key>], coin: bool) {
    let shape = |series| Shape { coin, series, blocks: 1, attempts: 1 };
    for &lie in AHEAD_POOLS[coin as usize] {
        let make = |m: &mut Meter| {
            end(ahead::pool(m, own, shape(1), Source::Engine, SEEDS, 20, &|_, _| {}).map(Some))
        };
        play(&mut Meter::new(5), Phase::Offline, lie, make);
    }
    let (mut meter, lies) = (Meter::new(5), AHEAD_BLOCKS[coin as usize]);
    let run = ahead::pool(&mut meter, own, shape(lies.len()), Source::Middle(0), SEEDS, 21, &|_, _| {});
    let mut run = run.expect("a pool");
    let foreign = ahead::approval(&own[0], 2, b"ct", b"a message");
    assert_eq!(run.pools[1].as_mut().expect("a signer").approve(&[0, 0], &foreign), Err(Abort::Refused));
    for &lie in lies {
        run.ahead = run.next.is_multiple_of(2);
        play(&mut meter, Phase::Online, lie, |m| end(run.block(m, b"ct", b"a message")));
    }
}

/// Refusals on dealt masks.
fn refused_dealt(own: &[Arc<glaze_helped::key::dealt::Key>]) {
    for (lies, source) in [(&DEALT_ENGINE[..], Source::Engine), (&DEALT_POOL, Source::Middle(0))] {
        for &lie in lies {
            let make = |m: &mut Meter| end(dealt::pool(m, own, ONE, source, SEEDS, 9, &|_, _| {}).map(Some));
            play(&mut Meter::new(7), Phase::Offline, lie, make);
        }
    }
    let (mut meter, layout) = (Meter::new(7), Layout { blocks: DEALT_BLOCKS.len(), attempts: 1 });
    let mut run =
        dealt::pool(&mut meter, own, layout, Source::Middle(0), SEEDS, 10, &|_, _| {}).expect("a pool");
    let foreign = common::approval(&run.group, &run.all, 2, b"ct", b"a message");
    assert_eq!(run.pools[0].approve(&[0, 0], &foreign), Err(Abort::Refused));
    for lie in DEALT_BLOCKS {
        run.ahead = run.next.is_multiple_of(2);
        play(&mut meter, Phase::Online, lie, |m| end(run.block(m, 0b101_0101, b"ct", b"a message")));
    }
}

/// A signer refuses after a fault of its own: a score that slipped, or a masked value that is too long.
#[cfg(feature = "lab")]
fn faults() {
    use glaze_helped::dealt::lab::{Cheat as Dealt, Lie::Slip};
    use glaze_helped::{ahead::lab::Cheat as Ahead, lab::Cheat};
    let (row, middle, all) =
        (find(Kind::Ramp, false, 5, 3).expect("a row"), Source::Middle(0), [0, 1, 2, 3, 4]);
    let stores = |plan| keys::deal(&plan, &SEEDS.get("deal", 0, 0)).expect("a key").0;
    let (online, m) = (stores(keys::plan(&row)), &mut Meter::new(5));
    let (own, task) =
        (keys::keys(&online, &all, &[]), Task { approvers: 7, stores: &online, ctx: b"", msg: b"" });
    for (slip, long_entry, long_kappa, step) in
        [(4, false, false, "prove"), (0, true, false, "prove"), (0, false, true, "roots")]
    {
        let cheat = Cheat { slip, long_entry, long_kappa, ..Cheat::default() };
        let run = common::pool(m, &own, ONE, middle, SEEDS, 0, &|_, p| p.cheat(cheat.clone()));
        assert_eq!(end(run.and_then(|mut r| r.block(m, task, &mut Vec::new()))), format!("{step} Own"));
    }
    let own = keys::keys(&stores(ahead::plan(&row)), &all, &[1, 2, 3]);
    for (coin, slip, long, step) in [(false, 4, 0, "prove"), (true, 0, 2, "prove"), (true, 0, 1, "roots")] {
        let (shape, cheat) =
            (Shape { coin, series: 1, blocks: 1, attempts: 1 }, Ahead { slip, long, ..Ahead::default() });
        let run = ahead::pool(m, &own, shape, middle, SEEDS, 0, &|_, p| p.cheat(cheat));
        assert_eq!(end(run.and_then(|mut r| r.block(m, b"", b""))), format!("{step} Own"));
    }
    let (own, m) = (dealt::dealt(&dealt::plan(7, 10, 2), SEEDS), &mut Meter::new(7));
    let slip =
        |_, p: &mut glaze_helped::dealt::session::Pool| p.cheat(Dealt { lie: Slip(4), ..Dealt::default() });
    let run = dealt::pool(m, &own, ONE, middle, SEEDS, 0, &slip);
    assert_eq!(end(run.and_then(|mut r| r.block(m, 0b101_0101, b"", b""))), "prove Own");
    println!("faults: each ended in a refusal");
}

#[cfg(not(feature = "lab"))]
fn faults() {
    panic!("this part needs the feature lab");
}

fn main() {
    let (part, seeds) = (std::env::var("KEY").unwrap_or_default(), SEEDS);
    if part == "faults" {
        return faults();
    }
    let rows = [
        ("ramp", Kind::Ramp, 5, 3, 0b10101),
        ("stock", Kind::Triangle, 5, 3, 0b11010),
        ("teams", Kind::Teams, 25, 6, 0b11 << 22 | 0b1_0011),
    ];
    for (name, kind, n, active, approvers) in rows {
        if !part.is_empty() && part != name {
            continue;
        }
        let plan = keys::plan(&find(kind, name == "stock", n, active).expect("a row"));
        let mut meter = Meter::new(n);
        meter.begin(Phase::Keygen);
        let (stores, source, layout) = if kind == Kind::Teams {
            let stores = keys::deal(&plan, &seeds.get("deal", 0, 0)).expect("a key").0;
            (stores, Source::Middle(0), Layout { blocks: 3, attempts: 1 })
        } else {
            let made = keys::generated(&mut meter, &plan, seeds);
            let (lies, unfit) = if kind == Kind::Ramp { (&KEYS[..5], 55) } else { (&KEYS[4..], 32) };
            refused_keys(&plan, &made, lies, unfit);
            (made.stores, Source::Engine, Layout { blocks: 4, attempts: 3 })
        };
        let (set, named) = keys::sets(&plan, 0);
        let own = keys::keys(&stores, &set, &named);
        let task = Task { approvers, stores: &stores, ctx: b"ct", msg: b"a message" };
        let sign = |number| {
            let run = common::pool(&mut meter, &own, layout, source, seeds, number, &|_, _| {});
            let mut run = run.expect("a pool");
            run.ahead = kind == Kind::Ramp;
            run.sign(&mut meter, task).ok().map(|_| (number, run.next))
        };
        let (number, block) = (0..8).find_map(sign).expect("a signature");
        println!("{name}: a signature from pool {number}, block {block}");
        let lies: [&[Lie]; 3] = match kind {
            Kind::Ramp => [&ENGINE, &POOL, &BLOCKS[1..]],
            Kind::Triangle => [&ENGINE[3..4], &[], &BLOCKS[..3]],
            Kind::Teams => [&[], &[], &OUTSIDE],
        };
        refused_online(&own, task, lies);
        if kind == Kind::Ramp {
            assert_eq!(unfit(&stores[0], 5303).key(&set, &named).err(), Some(Abort::Own));
        }
    }
    if part.is_empty() || part == "ahead" {
        let (plan, mut meter) = (ahead::plan(&find(Kind::Ramp, false, 5, 3).expect("a row")), Meter::new(5));
        let (stores, (set, signers)) =
            (keys::generated(&mut meter, &plan, seeds).stores, ahead::sets(&plan, 1));
        let own = keys::keys(&stores, &set, &signers);
        for coin in [false, true] {
            let shape = Shape { coin, series: 2, blocks: 2, attempts: 3 };
            let sign = |number| {
                let run = ahead::pool(&mut meter, &own, shape, Source::Engine, seeds, number, &|_, _| {});
                let mut run = run.expect("a pool");
                run.ahead = coin;
                run.sign(&mut meter, b"ct", b"a message").ok().map(|_| number)
            };
            let number = (0..8).map(|x| 2 * x + coin as u64).find_map(sign).expect("a signature");
            println!("ahead: a signature from pool {number}");
            refused_ahead(&own, coin);
        }
    }
    if part.is_empty() || part == "dealt" {
        let (plan, mut meter) = (dealt::plan(7, 10, 2), Meter::new(7));
        let stores = keys::generated(&mut meter, &plan, seeds).stores;
        let own = dealt::keys(&stores).expect("keys");
        let layout = Layout { blocks: 3, attempts: 3 };
        let sign = |number| {
            let run = dealt::pool(&mut meter, &own, layout, Source::Engine, seeds, number, &|_, _| {});
            let mut run = run.expect("a pool");
            run.ahead = true;
            run.sign(&mut meter, 0b101_0101, b"ct", b"a message").ok().map(|_| (number, run.next))
        };
        let (number, block) = (0..8).find_map(sign).expect("a signature");
        println!("dealt masks: a signature from pool {number}, block {block}");
        refused_dealt(&own);
        assert_eq!(unfit(&stores[0], 648).dealt_key().err(), Some(Abort::Own));
    }
}
