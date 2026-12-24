//! The smallest run of each session, and some runs without the sealed layer, for the check on secret branches and
//! addresses.
#![allow(clippy::result_large_err)]
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Hop, Meter, Phase};
use moulin_core::hash::Digest;
use moulin_majority::channel::Entry;
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::Turn;
use moulin_majority::host::{
    Kept, Keyed, Keying, Keys, Prepare, Preparing, StoreKey, ToGive, ToMake, ToTake, order,
};
use moulin_majority::sealed::{self, Source};
use moulin_majority::select::Selector;
use moulin_majority::{Step, key_file};

/// A meter that turns one bit in one message of machine 1.
fn turning(phase: Phase, step: usize, at: usize) -> Meter {
    let mut meter = Meter::new(12);
    meter.tamper(move |hop, mut message| {
        if hop == (Hop { phase, step, party: 1, from_party: true }) {
            message[at] ^= 1;
        }
        Some(message)
    });
    meter
}

/// A message as it leaves its party.
fn leaving<T>(step: Step<T>, keep: impl FnOnce(T)) -> Option<Vec<u8>> {
    let message = match step {
        Step::Send(message) => message,
        Step::Done(value, message) => {
            keep(value);
            message
        }
    };
    ct::open_slice(&message);
    Some(message)
}

/// Shares that were stored and read back, with their marks.
type Held = Vec<(Kept, Digest)>;

/// A batch and a phase through the module host, on a message or on the key file. It gives the signatures.
fn hosted_batch(
    world: &run::World,
    (key, keys): (&StoreKey, &[Keys]),
    held: &Held,
    file: bool,
) -> Vec<Vec<u8>> {
    let (on, secret) = (held[0].0.public(), |of, i| world.seeds.get(of, i, 0));
    let strings = [0, 1].map(|k| secret("salt", k + 2 * file as usize));
    let (mut desk, task) = Preparing::start(on, &[1, 2, 3], [4, 0, 0], &strings).unwrap();
    let start = |i: usize| {
        let source = Source::new(&secret("batch", i + 3 * file as usize), &secret("hedge", i), 0);
        let (party, first) = Prepare::start(&held[i].0, &keys[i], &task, source).unwrap();
        (party, leaving(Step::Send(first), |()| ()))
    };
    let ((mut parties, mut messages), mut ready): ((Vec<_>, Vec<_>), _) =
        ((0..3).map(start).unzip(), Vec::new());
    let mut led = loop {
        let (reply, led) = match desk.round(&messages).ok().unwrap() {
            Turn::Reply(reply) => (reply, None),
            Turn::Done(led, reply) => (reply, Some(led)),
        };
        for p in 0..3 {
            messages[p] =
                leaving(parties[p].round(&reply.to(p)).unwrap(), |own| ready.extend(own.map(|own| *own)));
        }
        if let Some(led) = led {
            break led;
        }
    };
    assert!(led.complaints(&[]).is_none());
    let left = led.left();
    let (mut desk, request) =
        if file { led.ask_key_file(&left, &[]) } else { led.ask(&left, b"", b"m") }.unwrap();
    let starts = ready.iter_mut().zip(held).map(|(own, (kept, mark))| match file {
        true => own.sign_key_file(kept, key, mark, &request).unwrap(),
        false => own.sign(&on.name, &request, b"", b"m").unwrap(),
    });
    let sent = |(phase, first)| (phase, leaving(Step::Send(first), |()| ()));
    let (mut phases, mut messages): (Vec<_>, Vec<_>) = starts.map(sent).unzip();
    loop {
        match led.round(&mut desk, &messages).ok().unwrap() {
            Turn::Done(signatures, _) => return signatures,
            Turn::Reply(reply) => (0..3).for_each(|p| {
                messages[p] = leaving(ready[p].round(&mut phases[p], &reply.to(p)).unwrap(), |()| ());
            }),
        }
    }
}

/// The rounds of a key run through the module host, with stored shares and marks.
fn hosted_run(
    key: &StoreKey,
    mut desk: sealed::Keying,
    starts: Vec<(Entry, Keying, Vec<u8>)>,
) -> (Shared, Held) {
    starts.iter().for_each(|(.., first)| ct::open_slice(first));
    let (mut parties, mut messages): (Vec<_>, Vec<_>) =
        starts.into_iter().map(|(keys, run, first)| ((keys, run), Some(first))).unzip();
    let mut read = Vec::new();
    loop {
        match desk.round(&messages).unwrap() {
            Turn::Reply(reply) => parties.iter_mut().enumerate().for_each(|(p, (keys, run))| {
                // An old party has left before the last rounds.
                messages[p] = run.round(&reply.to(p)).ok().map(|step| match step {
                    Keyed::Send(message) | Keyed::Leave(message) => message,
                    Keyed::Store => {
                        let stored = run.record(key, (keys, None)).unwrap();
                        read.push((p, Kept::read(key, &stored).unwrap()));
                        run.stored(key, &stored).unwrap()
                    }
                });
                messages[p].iter().for_each(|message| ct::open_slice(message));
            }),
            Turn::Done(on, reply) => {
                let mark = |(p, kept): (usize, Kept)| (kept, parties[p].1.confirm(&reply.to(p)).unwrap());
                return (on, read.into_iter().map(mark).collect());
            }
        }
    }
}

/// Key generation, signatures, the key file and a move to new keys through the module host.
fn hosts(world: &run::World, on: &Committee) {
    let secret = |of, i| world.seeds.get(of, i, 0);
    let key = StoreKey::new(&secret("store", 0)).unwrap();
    let bound = |stored: &[u8], to: &Committee, i: usize, tr: Option<&Digest>| {
        let record = Keys::bind((&key, stored), to, i as u8 + 1, tr).unwrap();
        (Keys::read(&key, &record).unwrap(), record)
    };
    let own = |i| bound(&Keys::given(&key, &secret("kem", i), &secret("hedge", i), order(on)), on, i, None);
    let (desk, task) = sealed::Keying::keygen(on, true);
    let make = |i| {
        let ((keys, record), approved) = (own(i), &mut Some(ToMake { to: on.hash() }));
        let source = Source::new(&secret("host", i), keys.hedge(), 0);
        let (run, first) = Keying::make(approved, on, (&keys, None), &task, source).unwrap();
        (record, run, first)
    };
    let (made, held) = hosted_run(&key, desk, (0..3).map(make).collect());
    let keys = Vec::from_iter((0..3).map(|i| own(i).0));
    hosted_batch(world, (&key, &keys), &held, false);
    let file = key_file::write(&made, &[], &hosted_batch(world, (&key, &keys), &held, true)[0]);
    let drawn = |i| Keys::draw(&key, &secret("fresh", i), 0x0101_0101_0101_0101).unwrap();
    let listed = Vec::from_iter((0..3).map(|i| Keys::read(&key, &drawn(i)).unwrap().public()));
    let next = Committee::new(3, &listed, &[1; 96]).unwrap();
    let (desk, task) = sealed::Keying::reshare(&made, &[1, 2, 3], &next, true).unwrap();
    let give = |i: usize| {
        let ((keys, record), approved) = (own(i), &mut Some(ToGive { name: made.name, to: next.hash() }));
        let source = Source::new(&secret("give", i), keys.hedge(), 0);
        let (run, first) = Keying::give((&held[i].0, approved), &next, &keys, &task, source).unwrap();
        (record, run, first)
    };
    let take = |i| {
        let from = [made.name, on.hash(), made.key.tr()];
        let (keys, record) = bound(&drawn(i), &next, i, Some(&from[2]));
        let source = Source::new(&secret("take", i), keys.hedge(), 0);
        let approved = &mut Some(ToTake { from, to: next.hash() });
        let (run, first) = Keying::take((&file, approved), &next, (&keys, None), &task, source).unwrap();
        (record, run, first)
    };
    hosted_run(&key, desk, (0..3).map(give).chain((0..3).map(take)).collect());
}

/// Key generation, a plain batch with its phase, a batch that ends in disclosures and a resharing, with the layer off.
fn unsealed() {
    let (mut world, mut meter) = (run::World::unsealed(6, Seeds::Fixed("ct")), Meter::new(12));
    let (first, second) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
    let shared = world.keygen(&mut meter, &first, 0).ok().unwrap();
    world.serve(&mut meter, &shared, 0, &mut Selector::new(3, 3, 4), false, 1).unwrap();
    let task = Task::batch(&shared, &[1, 2, 3], 4, 0, 0).unwrap();
    assert!(world.prepare(&mut turning(Phase::Offline, 5, 0), &shared, 0, task).is_err());
    world.reshare(&mut meter, &shared, 0, &[1, 2, 3], &second, 3).ok().unwrap();
}

fn main() {
    let (mut world, mut meter) = (run::World::new(12, Seeds::Fixed("ct")), Meter::new(12));
    let (first, second) = (world.committee(3, 0, 3), world.committee(7, 3, 9));
    let shared = world.keygen(&mut meter, &first, 0).ok().unwrap();
    world.serve(&mut meter, &shared, 0, &mut Selector::new(3, 3, 4), false, 1).unwrap();
    Share::read(&world.nodes[0].share.as_ref().unwrap().write()).unwrap();
    hosts(&world, &first);
    let task = Task::batch(&shared, &[1, 2, 3], 4, 0, 0).unwrap();
    let mut batch = world.prepare(&mut meter, &shared, 0, task.clone()).ok().unwrap();
    world.sign_key_file(&mut meter, &mut batch, 0, &task, (&shared, &[])).ok().unwrap();
    // A false product ends in disclosures and a replay, and a false view tag in handed tags.
    for at in [144, 0] {
        assert!(world.prepare(&mut turning(Phase::Offline, 5, at), &shared, 0, task.clone()).is_err());
    }
    let moved = world.reshare(&mut meter, &shared, 0, &[1, 2, 3], &second, 3).ok().unwrap();
    world.serve(&mut meter, &moved, 3, &mut Selector::new(9, 7, 4), true, 1).unwrap();
    let five = world.committee(3, 0, 5);
    world.nodes.iter_mut().for_each(|node| node.share = None);
    let on = world.keygen(&mut meter, &five, 0).ok().unwrap();
    let packed = Task::batch(&on, &[1, 2, 3, 4, 5], 4, 2, 3).unwrap();
    assert!(world.prepare(&mut turning(Phase::Offline, 5, 240), &on, 0, packed).is_err());
    unsealed();
}
