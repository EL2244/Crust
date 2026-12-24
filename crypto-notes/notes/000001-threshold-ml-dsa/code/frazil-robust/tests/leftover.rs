//! What the calls of a holder leave on the stack, in calm and beside lies.
#![cfg(target_os = "linux")]
mod common;
#[path = "../../large-engine/tests/common/stack.rs"]
#[allow(dead_code)]
mod stack;

use common::{Lie, World, generate, in_bodies, kems, once, real_set_up, terms};
use frazil_robust::coordinator::{Answer, Letters, Turn};
use frazil_robust::letter::{NEXT, STEP, SUMS};
use frazil_robust::{Approval, Party, key_for_claims};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;

const SEEDS: Seeds = Seeds::Run(3);

/// The call leaves a run of zeros about as long as its wipe, in KiB, and at most so many other bytes.
fn watched<T>(what: &str, (depth, most): (usize, usize), call: impl FnOnce() -> T) -> T {
    let (mut call, mut out) = (Some(call), None);
    let stack = stack::dump(&mut || out = Some(call.take().unwrap()()));
    let longest = stack.split(|&x| x != 0).map(<[u8]>::len).max().unwrap();
    let found = stack.iter().filter(|&&x| x != 0 && x != 0xa5).count();
    assert!(longest > 1024 * depth - 256 && found < most, "{what} {longest} {found}");
    out.unwrap()
}

/// Letters and answers until the coordinator sends no more.
fn drive(w: &mut World, lie: &mut Lie, mut turn: Turn) -> bool {
    loop {
        let (Letters { number, to }, end) = match turn {
            Turn::Send(letters) => (letters, None),
            Turn::Deliver(letters) => (letters, Some(false)),
            Turn::Signed(_, letters) => (letters, Some(true)),
            Turn::Empty => return false,
        };
        let mut answers = Vec::new();
        for (from, letter) in to {
            let party = &mut w.parties[from];
            let mut yes = Approval::new(party.group(), b"", b"m");
            let mut got = watched("answer", (512, 256), || party.answer(number, &mut yes, &letter)).ok();
            lie(from, party, &letter, &mut got);
            answers.extend(got.map(|bytes| Answer { from, number, bytes }));
        }
        if let Some(signed) = end {
            return signed;
        }
        turn = w.coordinator.round(&answers).unwrap();
    }
}

fn sign(mut lie: Lie) {
    let mut w = Box::new(World::made(&mut Meter::new(4), 1, Long::Aes, SEEDS).small(5));
    let mut turn = w.coordinator.begin(b"", b"m").unwrap();
    while !drive(&mut w, &mut lie, turn) {
        let batch = w.coordinator.prepare(5, true).unwrap();
        drive(&mut w, &mut lie, batch);
        turn = w.coordinator.resume().unwrap();
    }
    let party = &mut w.parties[0];
    watched("abandon", (4, 256), || party.abandon(u64::MAX));
    watched("withdraw", (4, 256), || party.withdraw(u64::MAX));
    watched("forget", (4, 256), || party.forget(u64::MAX));
    watched("discard", (4, 256), || party.discard());
}

fn start() {
    let ((holders, t), kems) = (terms(1, Long::Aes, SEEDS), kems(1, SEEDS));
    let (kem, claims, fresh) = (SEEDS.get("kem", 0, 0), SEEDS.get("claims", 0, 0), SEEDS.get("set-up", 0, 0));
    watched("key_for_claims", (256, 256), || key_for_claims(&claims));
    watched("set_up", (64, 1024), || holders.set_up((&t, 0), &kems, (&kem, &claims), &fresh).unwrap());
    let mut keys = real_set_up(&mut Meter::new(4), 1, Long::Aes, SEEDS);
    watched("generate", (64, 1536), || holders.generate(&keys[0], &claims, &fresh).unwrap());
    let (share, own) = (generate(&mut Meter::new(4), &keys, SEEDS).remove(0), keys.remove(0));
    watched("new", (512, 1 << 15), || Party::new(share, own, (&claims, &holders), &fresh).unwrap());
}

#[test]
fn calls_wipe_their_stack() {
    stack::deep(|| {
        start();
        sign(Box::new(|_, _, _, _| ()));
        for lie in [once(1, NEXT, 2, 5), in_bodies(1, 400), once(1, STEP, 9, 9), once(1, SUMS, 1, 700)] {
            sign(lie);
        }
    });
}
