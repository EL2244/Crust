//! Each call on secrets overwrites the frames that it used.
#![allow(clippy::result_large_err)]
mod common;
#[allow(dead_code)]
#[path = "../../common/ct/tests/support/left.rs"]
mod left;

use common::steps::*;
use harness::seed::Seeds;
use rime_earned::groups::run;
use rime_earned::{Row, fixed_set, groups, pieces};

const SEEDS: Seeds = Seeds::Run(4);
/// The KiB that a call overwrites.
const STEP: usize = 256;
const DEEP: usize = 640;

/// Runs a call on a thread of its own, and asks that it leaves nothing but the frames of the wipe and the values that
/// pass by value, whose secrets lie in boxes. The frames of the wipe show how deep it went.
#[track_caller]
fn wiped<T: Send>(kib: usize, call: impl FnOnce() -> T + Send) -> T {
    let (mut call, mut out) = (Some(call), None);
    let left = left::left(|| out = call.take().map(|f| f()));
    assert!(left.short == 0 && left.bytes < 2048 && left.depth > kib << 10, "{left:?}");
    out.unwrap()
}

#[test]
fn the_search_sees_a_frame_that_is_not_wiped() {
    let left = left::left(|| _ = std::hint::black_box(&mut [7u8; 8192]));
    assert!(left.bytes >= 4096 && left.depth < 1 << 14, "{left:?}");
}
#[test]
fn a_fixed_set_wipes_its_frames() {
    use fixed_set::{KeyGen, Next, Relay};
    let parties = common::fixed::holders(&Row::find(202).unwrap(), SEEDS).unwrap();
    let (d, mut checks) = (&parties[0].description, 0);
    let start =
        |p: &common::fixed::Holder| wiped(STEP, || KeyGen::start(&p.seed, d, &[1; 32]).unwrap()).release();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = parties.iter().map(start).unzip();
    let mut relay = Relay::new(d).unwrap();
    for _ in 0..4 {
        let replies = relay.round(&std::mem::take(&mut sent)).unwrap();
        for (k, reply) in std::mem::take(&mut runs).into_iter().zip(&replies) {
            let mut next = wiped(DEEP, || k.reply(reply).unwrap());
            while let Next::Check(search) = next {
                let tallies = vec![wiped(STEP, || search.part(0, search.samples()))];
                (next, checks) = (wiped(DEEP, || search.finish(tallies).unwrap()), checks + 1);
            }
            match next {
                Next::Round(next) => {
                    let (k, out) = next.release();
                    runs.push(k);
                    sent.push(out);
                }
                Next::Certified(done) => sent.push(done.release()),
                Next::Check(_) => unreachable!(),
            }
        }
    }
    let data = relay.finish(&sent).unwrap();
    wiped(STEP, || fixed_set::identity_key(&parties[1].seed).unwrap());
    wiped(DEEP, || fixed_set::recover(&parties[1].seed, d, &data).unwrap());
    assert!(checks > 0);
}
#[test]
fn replicated_pieces_wipe_their_frames() {
    use pieces::{KeyGen, Next, Relay};
    for row in [203, 204] {
        let parties = common::pieces::holders(&Row::find(row).unwrap(), Seeds::Run(3)).unwrap();
        let (d, mut stores) = (&parties[0].description, Vec::new());
        let start = |(i, p): (usize, &common::pieces::Holder)| {
            let fresh = Seeds::Run(3).get("run", i, 0);
            wiped(STEP, || KeyGen::start(&p.seed, d, &fresh).unwrap()).release()
        };
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = parties.iter().enumerate().map(start).unzip();
        let mut relay = Relay::new(d).unwrap();
        for _ in 0..7 {
            let reply = relay.round(&std::mem::take(&mut sent)).unwrap();
            for k in std::mem::take(&mut runs) {
                let done = match wiped(DEEP, || k.reply(&reply).unwrap()) {
                    Next::Round(next) => {
                        let (k, out) = next.release();
                        runs.push(k);
                        sent.push(out);
                        continue;
                    }
                    Next::Check(search) => {
                        let tallies = vec![wiped(STEP, || search.part(0, search.samples()))];
                        wiped(DEEP, || search.finish(tallies).unwrap())
                    }
                    Next::Certified(done) => *done,
                    Next::Back(..) => panic!("a true reply"),
                };
                stores.push(done.store().to_vec());
                sent.push(done.release());
            }
        }
        let public = relay.finish(&sent).unwrap();
        wiped(STEP, || pieces::enrol(&parties[1].seed).unwrap());
        wiped(DEEP, || pieces::load(&parties[1].seed, d, &stores[1], &public.signatures).unwrap());
    }
}
#[test]
fn a_run_on_groups_wipes_its_frames() {
    use run::{KeyGen, Next, Relay};
    let (own, d) = common::runs::enrolled(&Row::find(206).unwrap(), SEEDS);
    let start = |seed| wiped(DEEP, || KeyGen::start(seed, &d, 1, &[1; 64]).unwrap());
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = own.iter().map(start).unzip();
    let (mut relay, mut disks) = (Relay::new(&d).unwrap(), Vec::new());
    for _ in 0..4 {
        let replies = relay.round(&std::mem::take(&mut sent)).unwrap();
        for (k, reply) in std::mem::take(&mut runs).into_iter().zip(&replies) {
            match wiped(DEEP, || k.reply(reply).unwrap()) {
                Next::Round(k, out) => {
                    runs.push(k);
                    sent.push(out);
                }
                Next::Certified(done) => {
                    disks.push((*done.kid(), wiped(STEP, || done.string(&[9; 32]).unwrap())));
                    sent.push(done.release());
                }
            }
        }
    }
    let certificate = relay.round(&sent).unwrap().swap_remove(0);
    wiped(STEP, || groups::enrol(&own[1]).unwrap());
    wiped(DEEP, || run::load(&d, &disks[1].0, 1, disks[1].1.bytes(), &[9; 32], &certificate).unwrap());
}
#[test]
fn a_deal_wipes_its_frames() {
    use groups::{Deal, Receiver};
    let c = common::groups::Committee::new(&Row::find(205).unwrap(), SEEDS, 1);
    let (d, asks) = (&c.description, c.asks(1));
    let x = wiped(DEEP, || Receiver::start(&c.seeds[1], d, &[1; 64]).unwrap()).0;
    wiped(STEP, || groups::dealer_key(&c.dealer).unwrap());
    let deal = wiped(DEEP, || Deal::new(&c.dealer, d, &asks, &[2; 64]).unwrap());
    let drawn = (0..asks.len()).map(|i| wiped(STEP, || deal.drawn(i).unwrap())).collect();
    let dealt = wiped(DEEP, || deal.finish(drawn).unwrap());
    let taken = wiped(DEEP, || x.take(&dealt.parcels[1], &[9; 32])).ok().expect("a string");
    wiped(DEEP, || groups::load(d, &dealt.kid, 1, taken.string(), &[9; 32]).unwrap());
}
#[test]
fn the_steps_of_a_session_wipe_their_frames() {
    for at in ALL {
        let d = &mut Desk::new(at, 60);
        // The coordinator wipes the frames of the one call that hashes its seed.
        let r = wiped(16, || d.c.begin(d.set, &[1; 32]).unwrap()).1;
        wiped(STEP, || d.nodes[0].p.commit(&d.account, &[1; 48], &r[0]).unwrap());
        // A new rest, and a rest from memory.
        for _ in 0..2 {
            let (mut states, _, r) = commit(d);
            wiped(DEEP, || ok(open_one(d, 0, states.remove(0), &r[0])));
        }
        let (mut states, _, r) = open(d);
        wiped(STEP, || ok(refine_one(d, 0, states.remove(0), &r[0])));
        let (mut states, _, r) = refine(d);
        wiped(STEP, || ok(reveal_one(d, 0, states.remove(0), &r[0])));
        let (mut states, _, r) = reveal(d);
        wiped(STEP, || ok(sign_one(d, 0, states.remove(0), &r[0])));
        let (mut states, _, r) = wanted(d);
        wiped(STEP, || ok(respond_one(d, 0, states.remove(0), &r[0])));
    }
}
/// On a path that refuses early no inner call wipes, so the wipe of the call itself shows.
#[test]
fn an_early_refusal_wipes_as_deep() {
    assert!(wiped(STEP, || fixed_set::identity_key(&[0; 32])).is_err());
    assert!(wiped(STEP, || pieces::enrol(&[0; 64])).is_err());
    assert!(wiped(STEP, || groups::dealer_key(&[0; 64])).is_err());
    assert!(wiped(STEP, || fixed_set::KeyGen::start(&[1; 32], &[], &[2; 32]).err()).is_some());
    assert!(wiped(STEP, || pieces::KeyGen::start(&[1; 64], &[], &[2; 32]).err()).is_some());
    let c = common::groups::Committee::new(&Row::find(205).unwrap(), SEEDS, 1);
    let deal = groups::Deal::new(&c.dealer, &c.description, &c.asks(1), &[2; 64]).unwrap();
    assert!(wiped(STEP, || deal.drawn(10).err()).is_some());
    let d = &mut Desk::new(ALL[0], 61);
    assert!(wiped(STEP, || d.nodes[0].p.commit(&LEAD, &[1; 48], &[]).err()).is_some());
}
