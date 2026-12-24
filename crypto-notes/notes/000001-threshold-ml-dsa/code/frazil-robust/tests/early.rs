//! Two moves behind premise (H5) of proofs/frazil-robust-disputes.md: a dismiss or an abandon that comes early.
#![cfg(feature = "lab")]

mod common;
use common::{World, last};
use frazil_robust::Approval;
use frazil_robust::coordinator::{Answer, Letters, Turn};
use frazil_robust::letter::*;
use harness::{Meter, seed::Seeds};
use seed_engine::Set;

/// Holder 1 flips a bit of its answer number count to a kind, and a part may go ahead of each part of another kind.
/// It gives the holders that refuse and those that are active after the first event, or the count of such answers.
fn play(w: &mut World, mut turn: Turn, (kind, count): (u8, usize), early: Option<(u8, u8)>) -> [usize; 3] {
    let (mut seen, mut refused): (usize, Set) = (0, 0);
    while w.coordinator.counts().events == 0 {
        let Turn::Send(Letters { number, to }) = turn else { break };
        let (now, mut answers) = (last(&to[0].1).0, Vec::new());
        seen += (now == kind) as usize;
        for (from, letter) in to {
            let mut parts = open(&letter).unwrap();
            if let Some((part, _)) = early.filter(|x| x.1 == now) {
                let (at, len) = (parts.len() - 1, if part == DISMISS { 10 } else { 0 });
                parts.insert(at, (part, parts[at].1[..len].to_vec()));
            }
            let mut yes = Approval::new(w.parties[from].group(), b"", b"m");
            match w.parties[from].answer(number, &mut yes, &seal(&parts)) {
                Ok(mut bytes) => {
                    if from == 1 && now == kind && seen == count {
                        bytes[5] ^= 1;
                    }
                    answers.push(Answer { from, number, bytes });
                }
                Err(_) => refused |= 1 << from,
            }
        }
        turn = w.coordinator.round(&answers).unwrap();
    }
    [refused as usize, w.coordinator.active() as usize, seen]
}

/// A false term for a key of the coin starts a dispute among the signers 0, 1 and 2.
#[test]
fn a_dismiss_ahead_of_the_dispute_spares_the_cheater() {
    let end = |early| {
        let mut w = World::dealt(1, Seeds::Run(3), true).small(6);
        w.batch(&mut Meter::new(4));
        let turn = w.coordinator.begin(b"", b"m").unwrap();
        play(&mut w, turn, (NEXT, 2), early)
    };
    assert_eq!(end(None)[..2], [0, 0b1101]);
    assert_eq!(end(Some((DISMISS, DISPUTE)))[..2], [0b0111, 0b1011]);
}

/// A false message in the run for u fails its check, and all four give accounts.
#[test]
fn an_abandon_ahead_of_the_values_spares_the_cheater() {
    let end = |count, early| {
        let mut w = World::dealt(1, Seeds::Run(6), false).small(3);
        let turn = w.coordinator.prepare(3, true).unwrap();
        play(&mut w, turn, (STEP, count), early)
    };
    let count = end(0, None)[2] - 3;
    assert_eq!(end(count, None)[..2], [0, 0b1101]);
    assert_eq!(end(count, Some((ABANDON, ANSWER)))[..2], [0b1111, 0b0111]);
}
