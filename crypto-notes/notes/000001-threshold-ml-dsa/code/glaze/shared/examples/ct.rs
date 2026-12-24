//! One run for the check of secrets (code/ct.sh) at 5 of 7. In each form it makes a key, a pool on the engine and a
//! signature. It then plays refusals: altered messages and a failed key check in key generation (plain and bound form),
//! altered messages in the engine, pools and blocks, a signer whose kappa a fault has moved, which seals zeros in the
//! bound forms, and one whose masked kappa is too long for its message. It also watches the stack of close and of drops.
//! The plays from Toss on take dealt coins. FORM=plain, bound or late runs one form. The harness marks each seed secret,
//! so keys, coins and each call's fresh bytes are secret, and it opens each message that a party sends.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::bound::Step;
use common::rig::{CTX, MSG};
use common::{Source, bound, keys};
use harness::meter::{Hop, Silence, To, all};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use pingo::bound::Form;
use pingo::engine::Layout;
use pingo::key::{Group, Key, Store, Turn};
use pingo::params::Row;
use pingo::{Abort, hash, key, keygen, params, shape};
use std::cell::Cell;
use std::fmt::Debug;
use std::rc::Rc;
use std::sync::Arc;

const SEEDS: Seeds = Seeds::Fixed("ct");
const SET: [usize; 5] = [0, 2, 3, 5, 6];
const LAYOUT: Layout = Layout { blocks: 3, attempts: 2 };
const ONE: Layout = Layout { blocks: 1, attempts: 2 };
const TWO: Layout = Layout { blocks: 2, attempts: 2 };
/// Each attempt passes on these coins.
const MIDDLE: Source = Source::Middle(0);
/// With the first move of kappa the score misses the relation, and with the second the pad has no room.
const MOVES: [i64; 2] = [1 << 14, 1 << 17];
/// Runs of key generation whose key check fails, in the plain and in the bound form.
const FAILS: [u64; 2] = [225, 478];

/// A meter that flips a bit in the message to a party at one step of a phase, this many bytes before the last one.
fn flips(phase: Phase, step: usize, party: usize, back: usize) -> Meter {
    let (mut meter, at) = (Meter::new(7), Hop { phase, step, party, from_party: false });
    meter.tamper(move |hop, mut m| {
        if hop == at {
            let place = m.len() - 1 - back;
            m[place] ^= 1;
        }
        Some(m)
    });
    meter
}

/// Prints how a play ended, which must be as named.
fn ends<T, E: Debug>(play: &str, out: Result<T, E>, want: &str) {
    let end = out.err().map_or("no refusal".to_string(), |e| format!("{e:?}").replace('"', ""));
    println!("  {play}: {end}");
    assert!(end.contains(want), "{play} must end in {want}");
}

/// The key of a store, with a coefficient of kappa moved in the half that the score reads and the relation does not.
fn moved(store: &Store, by: i64) -> Arc<Key> {
    let mut key = store.key(&SET).expect("a key for the set");
    key.turns.iter_mut().flatten().for_each(|turn| turn.shape.kappa[200] += by);
    Arc::new(key)
}

/// The key of a store, in a group whose messages have too few bits for masked values.
fn narrowed(store: &Store) -> Arc<Key> {
    let record = key::record([&[1; 64]; 4], &[2; 32], &[0; 2816], &[[0; 256]; 6]);
    let mut group = Group::dealt(&store.group().d.row, &[1; 64], &record).expect("a group");
    group.d.extra -= 3;
    let (mut key, seeds) = (store.key(&SET).expect("a key"), store.group_seeds(&SET).expect("seeds"));
    let turns = key.turns.drain(..).map(|turn| turn.map(|turn| *turn)).collect();
    Arc::new(Key::dealt(Arc::new(group), &SET, key.place(), seeds, turns))
}

/// Runs a call that is no step of a round, and notes the secrets that it leaves on the stack as online step 9.
fn watched(call: impl FnOnce()) {
    ct::watch_stack((Phase::Online as usize, 9), call);
}

/// For each block of a pool: the step whose request changes, the place after the first active one that gets it, the
/// byte, and the end. The own score is the first of three, and a request of Answer to an idle signer ends in a folding.
const BLOCKS: [(usize, usize, usize, &str); 5] = [
    (0, 0, 0, "score, 0, Aborted(Test)"),
    (1, 0, 0, "score, 0, Aborted(Test)"),
    (2, 0, 5, "Aborted(Refused)"),
    (3, 3, 31, "no refusal"),
    (3, 0, 0, "Aborted(Test)"),
];

fn plain(row: &Row) {
    let mut meter = Meter::new(7);
    let make = |run| keys::make(&mut meter, row, SEEDS, run).ok().map(|made| (run, made));
    let (number, made) = (0..4).find_map(make).expect("a key");
    let mut keys: Vec<_> =
        SET.iter().map(|&i| Arc::new(made.stores[i].key(&SET).expect("a key for the set"))).collect();
    let pool = |meter: &mut Meter, keys: &[Arc<Key>], layout, source, number| {
        common::pool(meter, keys, layout, source, SEEDS, number, &|_, _| {})
    };
    let mut run = pool(&mut meter, &keys, LAYOUT, Source::Engine, 0).expect("a pool");
    run.ahead = true;
    run.sign(&mut meter, CTX, MSG).expect("a signature");
    println!("plain form: a signature from block {}", run.next);
    watched(|| drop(run));
    let (mut counts, last) = (Meter::new(7), Rc::new(Cell::new(0)));
    let seen = last.clone();
    counts.tamper(move |hop, m| {
        seen.set(hop.step);
        Some(m)
    });
    pool(&mut counts, &keys, ONE, Source::Engine, 1).expect("a pool");
    let mut left = pool(&mut meter, &keys, TWO, MIDDLE, 7).expect("a pool");
    (0..2).for_each(|b| left.commits(b).iter().for_each(|sent| ct::open_slice(sent)));
    (0..5).for_each(|place| watched(|| left.at(place).close(0)));
    watched(|| drop(left));

    for step in [1, 2, 4] {
        let out = keys::make(&mut flips(Phase::Keygen, step, 0, 0), row, SEEDS, number);
        ends("key generation", out, "Aborted(Test)");
    }
    ends("key generation", keys::make(&mut meter, row, SEEDS, FAILS[0]), "Aborted(Own)");
    let stored = [&hash::number(0)[..], &made.record, &SEEDS.get::<64>("seed and tag", 0, 0)].concat();
    let filed = (&key::kid(&made.record), 0);
    ends("load", keygen::load(&made.description, filed, &stored, &made.certificate), "Test");
    let own = &keys[0].turns[0].as_ref().expect("an active signer").shape;
    for (shift, want) in [(20, "Range"), (1, "Pad")] {
        let rest: Vec<_> = own.rest.iter().map(|p| p.map(|x| x << shift)).collect();
        ends("key check", shape::check(&made.group.d, &rest, own.scale), want);
        ends("the same at a load", Turn::dealt(&made.group, &rest, &rest), "Own");
    }
    // The first reply of the circuit, and the last reply of the check, which two steps follow.
    for step in [2, last.get() - 2] {
        let out = pool(&mut flips(Phase::Offline, step, 0, 0), &keys, ONE, Source::Engine, 2);
        ends("engine", out, "roots, 0, Aborted(Test)");
    }
    for step in [3, 4] {
        let out = pool(&mut flips(Phase::Offline, step, 0, 0), &keys, ONE, MIDDLE, 3);
        ends("pool", out, "Aborted(Test)");
    }
    let mut run = pool(&mut meter, &keys, Layout { blocks: 4, attempts: 2 }, MIDDLE, 4).expect("a pool");
    for (b, (step, after, back, want)) in BLOCKS[..4].iter().enumerate() {
        let out = run.block(&mut flips(Phase::Online, *step, SET[(b + after) % 5], *back), CTX, MSG);
        assert!(!matches!(out, Ok(Some(_))), "no signature");
        ends("block", out, want);
    }
    watched(|| drop(run));
    for (by, want) in MOVES.into_iter().zip(["prove, 1, Aborted(Own)", "score, 1, Aborted(Own)"]) {
        keys[1] = moved(&made.stores[SET[1]], by);
        let mut run = pool(&mut meter, &keys, ONE, MIDDLE, 5).expect("a pool");
        ends("moved kappa", run.block(&mut meter, CTX, MSG), want);
    }
    keys[1] = narrowed(&made.stores[SET[1]]);
    ends("long kappa", pool(&mut meter, &keys, ONE, MIDDLE, 6), "roots, 1, Aborted(Own)");
    watched(|| drop((keys, made)));
}

fn sealed(row: &Row, name: &str, form: Form) {
    let mut meter = Meter::new(7);
    let make = |run| keys::make_bound(&mut meter, row, form, SEEDS, run).ok().map(|made| (run, made.1));
    let (number, stores) = (0..4).find_map(make).expect("a key");
    let mut keys: Vec<_> = SET.iter().map(|&i| stores[i].key(&SET).expect("a key for the set")).collect();
    let pool = |meter: &mut Meter, keys: &[_], layout, source, number| {
        bound::pool(meter, keys, layout, source, SEEDS, number, false)
    };
    let sign = |number| {
        let mut run = pool(&mut meter, &keys, LAYOUT, Source::Engine, number).expect("a pool");
        run.ahead = form == Form::Late;
        run.sign(&mut meter, CTX, MSG).ok().map(|_| (number, run.next))
    };
    let (signed, block) = (2..9).find_map(sign).expect("a signature");
    println!("{name} form: a signature from pool {signed}, block {block}");

    // Both forms run one code for keys, and its earlier tests are those of the plain form.
    if form == Form::Bound {
        let out = keys::make_bound(&mut flips(Phase::Keygen, 4, 0, 0), row, form, SEEDS, number);
        ends("key generation", out, "Aborted(Test)");
        ends("key generation", keys::make_bound(&mut meter, row, form, SEEDS, FAILS[1]), "Aborted(Own)");
    }
    let out = pool(&mut flips(Phase::Offline, 2, 0, 0), &keys, ONE, Source::Engine, 10);
    ends("engine", out, "roots, 0, Aborted(Test)");
    // Toss, Ready and, under late binding, Echo.
    for step in 3..5 + usize::from(form == Form::Late) {
        let out = pool(&mut flips(Phase::Offline, step, 0, 0), &keys, ONE, MIDDLE, 11);
        ends("pool", out, "Aborted(Test)");
    }
    let mut run = pool(&mut meter, &keys, Layout { blocks: 5, attempts: 2 }, MIDDLE, 12).expect("a pool");
    for (b, (step, after, back, want)) in BLOCKS.iter().enumerate() {
        let out = run.block(&mut flips(Phase::Online, *step, SET[(b + after) % 5], *back), CTX, MSG);
        assert!(!matches!(out, Ok(Some(_))), "no signature");
        ends("block", out, want);
    }
    watched(|| drop(run));
    let mut left = pool(&mut meter, &keys, TWO, MIDDLE, 14).expect("a pool");
    (0..2).for_each(|b| left.commits(b).iter().for_each(|sent| ct::open_slice(sent)));
    (0..5).for_each(|place| watched(|| left.at(place).pool.close(0)));
    watched(|| drop(left));
    let mut ready = |meter: &mut Meter, key| {
        keys[1] = pingo::bound::Key::dealt(key, form, &keys::build(SET[1]));
        pool(meter, &keys, ONE, MIDDLE, 13)
    };
    let own = stores[SET[1]].plain();
    zeros(&mut ready(&mut meter, moved(own, MOVES[0])).expect("a pool"), &mut meter);
    let mut run = ready(&mut meter, moved(own, MOVES[1])).expect("a pool");
    ends("moved kappa", run.block(&mut meter, CTX, MSG), "score, 1, Aborted(Own)");
    ends("long kappa", ready(&mut meter, narrowed(own)), "roots, 1, Aborted(Own)");
    watched(|| drop((run, keys, stores)));
}

/// A block in which the signer at place 1 seals zeros, and then gets a request of Answer.
fn zeros(run: &mut bound::Run, meter: &mut Meter) {
    let (c, signers) = (&run.coordinator, &mut run.signers);
    let mut round = |ids: &[usize], each: &[Vec<u8>], step: Step| {
        meter.round(ids, signers, To::Each(each), |_, p, m| p.as_mut().expect("a signer").step(&step, m))
    };
    let sent = all(round(&SET[..3], &vec![c.commit(0); 3], Step::Commit)).expect("commit");
    let (mut s, each) = c.reveal(c.committed(0, &sent).expect("a block"), CTX, MSG).expect("requests");
    let sent = all(round(&SET, &each, bound::reveal())).expect("reveal");
    let each = c.revealed(&mut s, &sent).expect("requests");
    let sent = all(round(&SET[..3], &each, Step::Score)).expect("score");
    let each = c.scored_from(&mut s, &sent, 0).expect("requests").expect("an attempt passes").1;
    let mut sent = all(round(&SET, &each, Step::Prove)).expect("prove");
    let proofs = c.unsealed(&s, &sent).expect("proofs");
    let empty: Vec<bool> = proofs.iter().map(|proof| proof.iter().all(|&x| x == 0)).collect();
    assert_eq!(empty, [false, true, false], "one signer seals zeros");
    // With one bit changed, the coordinator takes the zeros for a proof.
    sent[1][64] ^= 1;
    let each = c.proved(&mut s, &sent).expect("proofs").expect("requests");
    let out = round(&SET[1..2], &each[1..2], Step::Answer).swap_remove(0);
    assert_eq!(out, Err(Silence::Aborted(Abort::Test)));
    println!("  moved kappa: zeros under the seal, and no answer");
}

fn main() {
    let (row, form) = (params::row(5, 7, 3).expect("a row"), std::env::var("FORM").unwrap_or_default());
    if form.is_empty() || form == "plain" {
        plain(&row);
    }
    for (name, kind) in [("bound", Form::Bound), ("late", Form::Late)] {
        if form.is_empty() || form == name {
            sealed(&row, name, kind);
        }
    }
}
