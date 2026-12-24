//! What Party::sign_and_tell gives, beside sign on the same seeds and beside the signature.
#[allow(dead_code)]
mod common;

use common::World;
use harness::Meter;
use harness::seed::Seeds;
use nunatak_cores::coordinator::Turn;
use nunatak_cores::party::{CLOSE, CTilde, ENTRY, MOST_ENTRIES, NEXT, REPLY};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::{Abort, Approval};
use seed_engine::keys::Long;

/// One round: what each signer was sent, answered and told, and whether the coordinator counted a release.
struct Round {
    sent: Vec<Vec<u8>>,
    answers: Vec<Vec<u8>>,
    told: Vec<Vec<CTilde>>,
    released: bool,
}

fn world(form: Form, f: usize, ahead: bool) -> World {
    let mut w =
        World::dealt(&Profile::row(form, f, 2 * f + 1, 3).unwrap(), Long::Aes, Seeds::Fixed("release"));
    w.coordinator.look_ahead = ahead;
    w
}

fn approval(w: &World, message: &[u8]) -> Approval {
    Approval::new(w.parties[0].group(), b"", message).unwrap()
}

/// Signs by one of the two calls. With hold it stops before it asks for a release, and gives these messages. The first
/// message goes without its first skip bytes.
fn sign(w: &mut World, message: &[u8], tell: bool, hold: bool, skip: usize) -> (Vec<Round>, Vec<Vec<u8>>) {
    let (a, mut rounds, mut due) = (approval(w, message), Vec::new(), false);
    let mut turn = w.coordinator.begin(b"", message).unwrap();
    loop {
        let mut sent = match turn {
            Turn::Send(sent) => sent,
            Turn::Signed(sig) => return (rounds, vec![sig]),
            Turn::Empty => {
                w.batch(&mut Meter::new(w.terms.n), 8).unwrap();
                turn = w.coordinator.resume().unwrap();
                continue;
            }
            Turn::Ask(_) => unreachable!(),
        };
        if hold && due && sent[0][0] == REPLY {
            return (rounds, sent);
        }
        if rounds.is_empty() {
            sent.iter_mut().for_each(|b| drop(b.drain(..skip)));
        }
        let each = w.signers.iter().zip(&sent).map(|(&j, b)| match tell {
            true => w.parties[j].sign_and_tell(&a, b).unwrap(),
            false => (w.parties[j].sign(&a, b).unwrap(), Vec::new()),
        });
        let (answers, told): (Vec<_>, Vec<_>) = each.unzip();
        let before = w.coordinator.counts;
        turn = w.coordinator.round(&answers).unwrap();
        due = w.coordinator.counts.nonces > before.nonces;
        rounds.push(Round { sent, answers, told, released: w.coordinator.counts.released > before.released });
    }
}

/// The answers are those of sign, each release is told once and no other step is, and the last one is the signature's.
#[test]
fn each_release_tells_its_hash_and_no_other_step_tells() {
    for (form, f, ahead) in [(Form::Exact, 1, false), (Form::Coarse, 1, true), (Form::Exact, 2, true)] {
        let (mut w, mut twin) = (world(form, f, ahead), world(form, f, ahead));
        for i in 0..3u8 {
            let (rounds, sig) = sign(&mut w, &[i], true, false, 0);
            let (plain, same) = sign(&mut twin, &[i], false, false, 0);
            assert!(sig == same && rounds.len() == plain.len());
            assert!(rounds.iter().zip(&plain).all(|(a, b)| a.sent == b.sent && a.answers == b.answers));
            assert!(rounds.iter().all(|r| r.told.iter().all(|t| t.len() == r.released as usize)));
            assert!(rounds.last().unwrap().told.iter().all(|t| t[0] == sig[0][..48]));
        }
    }
}

/// After the reply to the nonce: 0 Next, 1 Close, 2 Next and then a refused entry, 3 Next under another message, 4 Next
/// as entry 257, 5 Next as entry 256, 6 Next under the approval of another key.
#[test]
fn a_close_and_a_refusal_tell_nothing_beside_the_true_entries() {
    let sig = sign(&mut world(Form::Exact, 1, false), b"m", true, false, 0).1.remove(0);
    let other = Profile::row(Form::Exact, 1, 3, 3).unwrap();
    let other = World::dealt(&other, Long::Aes, Seeds::Fixed("another key"));
    for case in 0..7 {
        let mut w = world(Form::Exact, 1, false);
        let held = sign(&mut w, b"m", true, true, 0).1.remove(0);
        let (reply, next) = held.split_at(held.len() - ENTRY);
        let (a, j) = (approval(&w, b"m"), w.signers[0]);
        assert_eq!((next[0], w.parties[j].sign_and_tell(&a, reply)), (NEXT, Ok((vec![], vec![]))));
        let idle = |count: usize| [CLOSE, 0, 0, 0, 0, 0, 0, 0, 0, 255].repeat(count);
        let entries = match case {
            1 => [&[CLOSE], &next[1..]].concat(),
            2 => [next, next].concat(),
            4 => [&idle(MOST_ENTRIES), next].concat(),
            5 => [&idle(MOST_ENTRIES - 1), next].concat(),
            _ => next.to_vec(),
        };
        let under = match case {
            3 => approval(&w, b"n"),
            6 => approval(&other, b"m"),
            _ => approval(&w, b"m"),
        };
        let got = w.parties[j].sign_and_tell(&under, &entries).map(|x| x.1.concat());
        let (told, order) = (Ok(sig[..48].to_vec()), Err(Abort::Order));
        let want = [&told, &Ok(vec![]), &order, &order, &Err(Abort::Malformed), &told, &order];
        assert_eq!(&got, want[case], "case {case}");
        // The attempt has closed in each case.
        assert_eq!(w.parties[j].sign_and_tell(&a, next).err(), Some(Abort::Order));
    }
}

/// Two attempts wait for their release. One call tells both in order, as two calls do.
#[test]
fn two_releases_in_one_call_are_told_in_order() {
    let mut ends = Vec::new();
    for together in [true, false] {
        let mut w = world(Form::Coarse, 1, false);
        w.batch(&mut Meter::new(3), 32).unwrap();
        let first = sign(&mut w, b"m", true, true, 0).1.remove(0);
        // The next signing begins with the Close of the first attempt, which is left out.
        let second = sign(&mut w, b"m", true, true, ENTRY).1.remove(0);
        let (a, j) = (approval(&w, b"m"), w.signers[0]);
        let calls = if together { vec![[first, second].concat()] } else { vec![first, second] };
        let got: Vec<_> = calls.iter().map(|b| w.parties[j].sign_and_tell(&a, b).unwrap()).collect();
        let (out, told): (Vec<_>, Vec<_>) = got.into_iter().unzip();
        ends.push((out.concat(), told.concat()));
    }
    assert!(ends[0] == ends[1] && ends[0].1.len() == 2 && ends[0].1[0] != ends[0].1[1]);
}
