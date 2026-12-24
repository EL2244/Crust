//! The calls run on the stack that the README names. A shorter stack ends the process.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::{KeyGen, Next, Options, Relay, Session, Signer, Suite};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

const SEEDS: Seeds = Seeds::Fixed("stack");

/// KiB of stack for a step of a session, a reply of key generation and a call that checks recovery data, in rising
/// order, for the release profile. Builds with debug assertions get twice as much, and the named variables give other
/// numbers.
const KINDS: [(&str, usize); 3] = [("STEP_KIB", 400), ("REPLY_KIB", 672), ("DATA_KIB", 1024)];
const STEP: usize = 0;
const REPLY: usize = 1;
const DATA: usize = 2;
/// The kind of call that runs on its short stack.
static TIGHT: AtomicUsize = AtomicUsize::new(STEP);

/// Runs the call on a new thread. A new thread may get the stack of one that has ended, if this is at most four times
/// as large. So one kind is tight at a time, in rising order, and the other kinds get 64 MiB.
fn on<T: Send>(kind: usize, call: impl FnOnce() -> T + Send) -> T {
    let (name, kib) = KINDS[kind];
    let kib = if cfg!(debug_assertions) { 2 * kib } else { kib };
    let kib = std::env::var(name).map_or(kib, |x| x.parse().expect("a number"));
    let kib = if kind == TIGHT.load(Relaxed) { kib } else { 64 << 10 };
    let thread = std::thread::Builder::new().stack_size(kib << 10);
    std::thread::scope(|s| thread.spawn_scoped(s, call).unwrap().join().unwrap())
}

/// The replies of one run of key generation at 3 of 5, each on a thread of its own.
fn replies(suite: Suite) {
    let seeds: Vec<[u8; 32]> = (0..5).map(|i| SEEDS.get("seed", i, 0)).collect();
    let keys: Vec<_> = seeds.iter().map(|s| rime::identity_key(s).unwrap()).collect();
    let options = Options { bound: false, wanted: false, attempts: 0 };
    let description = rime::describe_with(suite, options, 3, b"demo", &keys);
    let mut relay = Relay::new(&description).unwrap();
    let start =
        |i: usize| KeyGen::start_at(i as u16 + 1, &seeds[i], &description, &SEEDS.get("run", i, 0)).unwrap();
    let (mut runs, mut messages): (Vec<_>, Vec<_>) = (0..5).map(start).map(|(r, m)| (Box::new(r), m)).unzip();
    while !runs.is_empty() {
        let replies = relay.round(&messages).unwrap();
        messages.clear();
        for (run, reply) in std::mem::take(&mut runs).into_iter().zip(&replies) {
            match on(REPLY, || run.reply(reply)).unwrap() {
                Next::Round(run, message) => {
                    runs.push(run);
                    messages.push(message);
                }
                Next::Certified(message) => messages.push(message),
            }
        }
    }
}

/// Recovery and the checks of recovery data, then the steps of one session, each on a thread of its own.
fn recovery_and_steps(suite: Suite) {
    let (data, parties) = common::keygen(&mut Meter::new(5), suite, false, 3, 5, SEEDS).unwrap();
    let d = &parties[0].description;
    let recover = |i: usize| on(DATA, || Box::new(Signer::recover(&parties[i].seed, d, &data).unwrap()));
    let signers: Vec<_> = (0..5).map(recover).collect();
    let group = on(DATA, || Box::new(rime::group(d, &data).unwrap()));
    let acks: Vec<_> = signers.iter().map(|s| on(STEP, || s.acknowledge(&[1; 32]).unwrap())).collect();
    on(DATA, || rime::confirm(d, &data, &acks).unwrap());
    let (signers, set) = (&signers[..3], 0b111);
    let (offers, handles): (Vec<_>, Vec<_>) = (0..3).map(|i| signers[i].offer(&[i as u8; 48])).unzip();
    let (mut session, requests) = Session::begin(&group, set, &handles, &[[7; 32]; 3]).unwrap();
    let (mut states, mut values) = (Vec::new(), Vec::new());
    for ((s, o), q) in signers.iter().zip(offers).zip(&requests) {
        let (c, _, value) = on(STEP, || s.commit(o, q, &[9; 48]).unwrap());
        states.push(c);
        values.push(value);
    }
    session.committed(&group, &values).unwrap();
    let requests = session.reveal(b"", b"message").unwrap();
    let (mut revealed, mut values) = (Vec::new(), Vec::new());
    for ((s, c), q) in signers.iter().zip(states).zip(&requests) {
        let step = || s.reveal(s.read_reveal(c, q).unwrap(), group.gid(), set, b"", b"message").unwrap();
        let (r, value) = on(STEP, step);
        revealed.push(r);
        values.push(value);
    }
    let requests = on(STEP, || session.revealed(&group, &values).unwrap());
    let each = signers.iter().zip(revealed).zip(&requests);
    let values: Vec<_> = each.map(|((s, r), q)| on(STEP, || s.sign(r, q).unwrap())).collect();
    on(STEP, || session.signed(&group, &values).unwrap());
}

#[test]
fn the_calls_fit_their_stack() {
    for kind in [STEP, REPLY, DATA] {
        TIGHT.store(kind, Relaxed);
        for suite in [1, 3].map(|byte| Suite::of(byte).unwrap()) {
            replies(suite);
            recovery_and_steps(suite);
        }
    }
}
