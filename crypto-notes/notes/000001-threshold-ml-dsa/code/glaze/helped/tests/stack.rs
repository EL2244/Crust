//! Each call of a party on secrets, in each form, overwrites the frames that it used, also where it refuses.
#![cfg(target_os = "linux")]
#[allow(dead_code)]
#[path = "common/ahead_rig.rs"]
mod ahead_rig;
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod dealt_support;
#[path = "../../../common/ct/tests/support/left.rs"]
mod left;

use ahead_rig::Step;
use common::rig::{CTX, LAYOUT, MSG, World, ramp, teams, triangle};
use common::{ahead, approval, keys};
use glaze_helped::ahead::Pool as Ahead;
use glaze_helped::dealt::engine::{Engine, Parts, Replies};
use glaze_helped::key::{Key, Outside, Store};
use glaze_helped::keygen::{self, KeyGen, Next, Relay};
use glaze_helped::rows::{Kind, find};
use glaze_helped::{Abort, coordinator, dealt, session};
use harness::seed::Seeds;
use std::hint::black_box;
use std::sync::Arc;

type Reply = Result<Vec<u8>, Abort>;

/// Calls f below some room, so that the search sees all of its frames.
#[inline(never)]
fn lower(f: &mut dyn FnMut()) {
    let room = [0u8; 4096];
    black_box(&room);
    f();
    black_box(&room);
}

/// Runs one call, whose arguments are formed before, and reads the stack that it leaves.
fn read<T: Send>(call: impl FnOnce() -> T + Send) -> (T, left::Left) {
    let (mut call, mut out) = (Some(call), None);
    let left = left::left(|| lower(&mut || out = call.take().map(|f| f())));
    (out.unwrap(), left)
}

/// Fewer than most bytes stay. Values that a call takes or gives by value lie above the wipe. The count does not tell
/// what they hold.
fn within<T: Send>(name: &str, most: usize, call: impl FnOnce() -> T + Send) -> T {
    let (out, left) = read(call);
    assert!(left.short == 0 && left.bytes < most, "{name} {left:?}");
    out
}

/// A step of a pool leaves few bytes, such as addresses and lengths.
fn watched<T: Send>(name: &str, call: impl FnOnce() -> T + Send) -> T {
    within(name, 256, call)
}

/// A call that only wipes and frees blocks leaves the frames of the allocator.
fn freeing(call: impl FnOnce() + Send) {
    let left = read(call).1;
    assert!(left.short == 0 && left.bytes < 1024, "{left:?}");
}

/// One call at each place.
fn round<P: Send>(name: &str, pools: &mut [P], call: impl Fn(usize, &mut P) -> Reply + Sync) -> Vec<Vec<u8>> {
    pools.iter_mut().enumerate().map(|(p, x)| watched(name, || call(p, x)).unwrap()).collect()
}

/// Fresh bytes for each place.
fn fresh<const N: usize>(what: &str, t: usize) -> Vec<[u8; N]> {
    (0..t).map(|p| Seeds::Fixed("stack").get(what, p, 0)).collect()
}

/// A message with its last bit changed.
fn bent(m: &[u8]) -> Vec<u8> {
    let mut out = m.to_vec();
    *out.last_mut().unwrap() ^= 1;
    out
}

#[test]
fn the_search_sees_a_frame_that_stays() {
    #[inline(never)]
    fn stays() {
        black_box(&mut [7u8; 8192]);
    }
    let left = left::left(stays);
    assert!(left.bytes > 4096 && left.wiped() == cfg!(debug_assertions));
}

#[test]
fn keys() {
    let row = find(Kind::Ramp, false, 5, 3).unwrap();
    let plan = keys::plan(&row);
    let (own, run) = (fresh::<64>("party", 5), fresh::<64>("run", 5));
    let description = keygen::describe(&plan, &own.iter().map(keygen::enrol).collect::<Vec<_>>()).unwrap();
    watched("enrol", || drop(keygen::enrol(&own[0])));
    let (did, mut relay) = (keygen::digest(&description), Relay::new(&description).unwrap());
    let start = |i: usize| within("start", 512, || KeyGen::start(&own[i], &did, i, &description, &run[i]));
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..5).map(|i| start(i).unwrap()).unzip();
    let (mut disks, mut told) = (Vec::new(), Vec::<Vec<u8>>::new());
    while disks.is_empty() {
        let replies = relay.round(&std::mem::take(&mut sent)).unwrap();
        let again = |k: KeyGen, m: &Vec<u8>| match k.reply(m) {
            Ok(Next::Send(k, _)) => *k,
            _ => panic!("a run repeats"),
        };
        let (twin, other) = (told.iter().fold(start(0).unwrap().0, again), bent(&replies[0]));
        // In the list of round 3 this bit lies in another party's padded contribution, which passes (G6).
        assert_eq!(within("other reply", 1536, || twin.reply(&other).is_err()), told.len() != 2);
        told.push(replies[0].clone());
        for (k, m) in std::mem::take(&mut runs).into_iter().zip(&replies) {
            match within("reply", 1536, || k.reply(m)).unwrap() {
                Next::Send(k, out) => (runs.push(*k), sent.push(out)).0,
                Next::Certify(_, stored, out) => (disks.push(stored), sent.push(out)).0,
            }
        }
    }
    let (certificate, (_, kid, record)) =
        (relay.round(&sent).unwrap().remove(1), keygen::named(&description, &disks[1]).unwrap());
    // The test of the certificate reads public values and reaches below the wipe. The work on the seeds follows it,
    // from the same frame, and stays inside.
    let public = left::left(|| drop(keygen::verify(&description, &kid, &record, &certificate)));
    let (damaged, load) =
        (bent(&disks[1]), |x: &[u8]| keygen::load(&description, (&kid, 1), x, &certificate));
    let ((store, good), (none, bad)) = (read(|| load(&disks[1])), read(|| load(&damaged)));
    let (store, seeds) = (store.unwrap(), disks[1][2 + record.len()..disks[1].len() - 32].to_vec());
    let tail = read(|| Store::dealt(store.group().clone(), 1, seeds).map(drop)).1;
    assert!(
        none.is_err() && good.depth.saturating_sub(public.depth) + tail.depth < 1 << 18,
        "{good:?} {tail:?}"
    );
    for left in [good, bad] {
        assert!(left.short == 0 && left.bytes < public.bytes, "{left:?} {public:?}");
    }
    within("key", 512, || drop(store.key(&[0, 1, 2, 3, 4], &[])));
    let stores = dealt_support::stores(7);
    within("key for dealt masks", 1536, || drop(stores[1].dealt_key().unwrap()));
    let w = teams();
    let outside = Outside {
        did: w.keys[0].group().did,
        kid: w.keys[0].group().kid,
        party: 3,
        ctx: CTX.to_vec(),
        message: MSG.to_vec(),
    };
    watched("approve from outside", || w.stores[3].approve(&[2, 0, 0, 0, 0, 0, 0, 0], &outside)).unwrap();
}

/// A pool on the engine, up to Ready.
fn online_pool(w: &'static World) {
    let (keys, t) = (&w.keys, w.keys.len());
    let (mut c, request) =
        coordinator::Coordinator::new(keys[0].group().clone(), keys[0].set(), keys[0].active(), LAYOUT)
            .unwrap();
    let (names, roots) = (fresh::<64>("name", t), fresh::<32>("roots", t));
    let name = |p: usize| {
        let key = keys[p].clone();
        within("name", 512, || session::Pool::name(key, &request, LAYOUT, &names[p])).unwrap()
    };
    let (mut pools, sent): (Vec<_>, Vec<_>) = (0..t).map(name).unzip();
    let list = c.named(&sent).unwrap();
    let mut sent = round("start", &mut pools, |_, x| x.start(&list));
    let last = loop {
        match c.coins(&sent).unwrap() {
            coordinator::After::Coins(m) => sent = round("coins", &mut pools, |_, x| x.coins(&m)),
            coordinator::After::Roots(m) => break m,
        }
    };
    let sent = round("roots", &mut pools, |p, x| x.roots(&last[p], &roots[p]));
    let lists = c.rooted(&sent).unwrap();
    let sent = round("toss", &mut pools, |p, x| x.toss(&lists[p]));
    let toss = c.tossed(&sent).unwrap();
    let other = bent(&toss);
    assert!(watched("refused ready", || pools[0].ready(&other).is_err()));
    round("ready", &mut pools[1..], |_, x| x.ready(&toss).map(|()| Vec::new()));
    freeing(|| drop(pools));
}

/// The steps of block 0 at each place, on honest requests and up to one that is too long.
fn online_block(w: &'static World) {
    for place in 0..w.keys.len() {
        let steps = w.passing().steps_of(place);
        for long in steps.iter().copied().chain([5]) {
            let mut run = w.passing();
            if place % 2 == 0 {
                watched("ahead", || run.at(place).ahead(0)).unwrap();
            }
            let (party, approves) = (run.order[place], run.approves(place));
            let approved = approval(&run.group, &run.set, party, CTX, MSG);
            let bytes = ["commit", "score"].map(|what| run.seeds.get(what, party, 0));
            for &step in steps.iter().filter(|&&step| step <= long) {
                let mut m = run.request(place, step);
                m.extend((step == long).then_some(0));
                let pool = run.at(place);
                let out = watched(["commit", "reveal", "score", "prove", "answer"][step], || match step {
                    0 => pool.commit(&m, &bytes[0]),
                    1 if approves => pool.approve(&m, &approved),
                    1 => pool.help(&m),
                    2 => pool.score(&m, &bytes[1]),
                    3 => pool.prove(&m),
                    _ => pool.answer(&m),
                });
                assert_eq!(out.is_err(), step == long);
            }
            freeing(|| run.at(place).close(1));
        }
    }
}

#[test]
fn helpers_online() {
    for w in [ramp(), triangle()] {
        online_pool(w);
        online_block(w);
    }
    online_block(teams());
}

/// A pool with helpers ahead and its first block, up to a step at which place 0 gets a request that is too long.
fn ahead_until(coin: bool, long: Step) {
    let mut rig = ahead_rig::Rig::on(ahead_rig::small(), ahead_rig::shape(coin), Seeds::Fixed("rig"));
    let approve = |k: &Arc<Key>| ahead::approval(k, k.party(), ahead_rig::CTX, ahead_rig::MSG);
    let (approved, bytes): (Vec<_>, _) = (rig.keys.iter().map(approve).collect(), fresh::<32>("bytes", 5));
    if long != Step::Done {
        rig.until(long).unwrap();
    }
    while rig.step != Step::Done {
        let (step, asks, name) = (rig.step, rig.asks.clone(), format!("{:?}", rig.step));
        if step == Step::Roots {
            rig.pools.iter_mut().for_each(|p| p.deal(rig.masked.clone()));
        }
        if step == Step::Commit {
            watched("ahead", || rig.pools[1].ahead(0)).unwrap();
        }
        let call = |p: usize, x: &mut Ahead, m: &[u8]| match step {
            Step::Start => x.start(m),
            Step::Engines(_) => x.engines(m),
            Step::Roots => x.roots(m, &bytes[p]),
            Step::Toss => x.toss(m),
            Step::Echo => x.echo(m),
            Step::Ready => x.ready(m).map(|()| Vec::new()),
            Step::Commit => x.commit(m, &bytes[p]),
            Step::Reveal => x.approve(m, &approved[p]),
            Step::Score => x.score(m, &bytes[p]),
            Step::Prove => x.prove(m),
            Step::Coin => x.coin(m),
            Step::Second => x.second(m),
            Step::Open => x.open(m),
            _ => x.answer(m),
        };
        if step == long {
            let m = [&asks[0][..], &[0]].concat();
            assert!(watched(&name, || call(0, &mut rig.pools[0], &m)).is_err());
            break;
        }
        rig.sent = round(&name, &mut rig.pools[..asks.len()], |p, x| call(p, x, &asks[p]));
        rig.relay();
    }
    assert_eq!(rig.signature.is_some(), long == Step::Done);
    freeing(|| rig.pools[1].close(0));
    freeing(|| drop(rig.pools));
}

#[test]
fn helpers_ahead() {
    use Step::*;
    let (key, names) = (&ahead_rig::small()[0], fresh::<64>("name", 1));
    for coin in [false, true] {
        let z = ahead_rig::shape(coin);
        let made = glaze_helped::ahead::Coordinator::new(key.group().clone(), key.set(), key.active(), z);
        let (request, key) = (made.unwrap().1, key.clone());
        within("name", 512, || Ahead::name(key, &request, [2; 3], &names[0]).map(drop)).unwrap();
        let second: &[Step] = if coin { &[Coin, Second] } else { &[] };
        let all =
            [Done, Start, Engines(1), Engines(20), Roots, Toss, Echo, Ready, Commit, Reveal, Score, Prove];
        [&all[..], second, &[Open, Answer]].concat().into_iter().for_each(|long| ahead_until(coin, long));
    }
}

#[test]
fn dealt_masks() {
    use dealt_support::{Rig, SMALL, seven};
    let (mut rig, list) = Rig::named(seven(), SMALL, Seeds::Fixed("rig"));
    let request = dealt::coordinator::Coordinator::new(rig.group.clone(), SMALL).unwrap().1;
    let (names, key, bytes) = (fresh::<64>("name", 1), seven()[0].clone(), fresh::<32>("bytes", 8));
    within("name", 512, || dealt::session::Pool::name(key, &request, SMALL, &names[0]).map(drop)).unwrap();
    let mut sent = round("start", &mut rig.pools, |_, x| x.start(&list));
    let last = loop {
        match rig.c.coins(&sent).unwrap() {
            dealt::coordinator::After::Coins(m) => {
                sent = round("coins", &mut rig.pools, |p, x| x.coins(&m[p], &bytes[p]))
            }
            dealt::coordinator::After::Roots(m) => break m,
        }
    };
    round("roots", &mut rig.pools, |p, x| x.roots(&last[p], &bytes[p], &bytes[p + 1]));
    // The engine alone, in its first two calls.
    let parts = |i: usize| Parts { d: &seven()[i].group().d, keys: seven()[i].groups() };
    let (pid, start) = (rig.pid(), |i, pid| within("engine", 512, || Engine::start(parts(i), pid, SMALL)));
    let (mut engines, sent): (Vec<_>, Vec<_>) = (0..7).map(|i| start(i, &pid)).unzip();
    let mut relay = dealt::engine::Relay::new(parts(0).d, 2, &pid, SMALL);
    let (Replies::Each(each) | Replies::Last(each, _)) = relay.round(&sent).unwrap();
    let first = engines.remove(0);
    within("step", 1280, || first.step(parts(0), &each[0], &bytes[0]).map(drop)).unwrap();
    let (mut rig, each) = Rig::before_toss(seven());
    let sent = round("toss", &mut rig.pools, |p, x| x.toss(&each[p]));
    let list = rig.c.tossed(&sent).unwrap();
    let sent = round("link", &mut rig.pools, |p, x| x.link(&list, &bytes[p]));
    let each = rig.c.linked(&sent).unwrap();
    round("ready", &mut rig.pools, |p, x| x.ready(&each[p]).map(|()| Vec::new()));
    round("ahead", &mut rig.pools[..3], |_, x| x.ahead(0).map(|()| Vec::new()));
    let sent = round("commit", &mut rig.pools, |p, x| x.commit(&[0, 0], &bytes[p]));
    let block = rig.c.committed(0, &sent).unwrap();
    let (v, set) = (rig.approvers, [0, 1, 2, 3, 4, 5, 6]);
    let (mut s, each) = rig.c.reveal(block, v, CTX, MSG).unwrap();
    let approved = set.map(|i| approval(&rig.group, &set, i, CTX, MSG));
    let sent = round("reveal", &mut rig.pools, |p, x| match (v >> p) & 1 {
        1 => x.approve(&each[p], &approved[p]),
        _ => x.help(&each[p]),
    });
    let request = rig.c.revealed(&mut s, &sent).unwrap();
    let sent = round("score", &mut rig.pools, |p, x| x.score(&request, &bytes[p]));
    let request = rig.c.scored(&mut s, &sent, 0).unwrap().unwrap().1;
    let sent = round("prove", &mut rig.pools, |p, x| x.prove(&request, &bytes[p]));
    let each = rig.c.proved(&mut s, &sent).unwrap();
    let short = &each[0][1..];
    assert!(watched("refused answer", || rig.pools[0].answer(short)).is_err());
    round("answer", &mut rig.pools[1..], |p, x| x.answer(&each[p + 1]));
    freeing(|| rig.pools[1].close(1));
    freeing(|| drop(rig.pools));
}
