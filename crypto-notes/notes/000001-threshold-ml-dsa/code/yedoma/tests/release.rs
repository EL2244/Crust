//! What Party::sign_and_tell gives, beside sign on the same seeds and beside the signature.
mod common;

use common::World;
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::keys::Long;
use seed_engine::program::members;
use yedoma::coordinator::Turn;
use yedoma::party::{CLOSE, CTilde};
use yedoma::profile::Profile;
use yedoma::{Abort, Approval};

/// One round: what each online party was sent, answered and told.
struct Round {
    sent: Vec<Vec<u8>>,
    answers: Vec<Vec<u8>>,
    told: Vec<Option<CTilde>>,
}

fn world(p: &Profile, at_once: usize, run: u64) -> World {
    let mut w = World::dealt(p, Long::Aes, Seeds::Run(run));
    #[cfg(feature = "lab")]
    {
        w.ideal = Some(yedoma::ideal::Twist::default());
    }
    w.coordinator.at_once = at_once;
    w
}

/// Signs by one of the two calls. It stops before round number stop, and else gives the signature.
fn sign(w: &mut World, message: &[u8], tell: bool, stop: usize) -> (Vec<Round>, Vec<u8>) {
    let approval = Approval::new(w.parties[0].group(), b"", message).unwrap();
    let (ids, mut rounds) = (members(w.coordinator.sets().0), Vec::new());
    let mut turn = w.coordinator.begin(b"", message).unwrap();
    while rounds.len() < stop {
        let (sent, closes) = match turn {
            Turn::Send(sent) => (sent, false),
            Turn::Empty(close) => (close, true),
            Turn::Signed(sig) => return (rounds, sig),
        };
        let each = ids.iter().zip(&sent).map(|(&j, b)| match tell {
            true => w.parties[j].sign_and_tell(Some(&approval), b).unwrap(),
            false => (w.parties[j].sign(Some(&approval), b).unwrap(), None),
        });
        let (answers, told): (Vec<_>, Vec<_>) = each.unzip();
        if closes {
            w.batch(&mut Meter::new(w.terms.n), 8).unwrap();
        }
        turn = if closes { w.coordinator.resume() } else { w.coordinator.round(&answers) }.unwrap();
        rounds.push(Round { sent, answers, told });
    }
    (rounds, Vec::new())
}

fn profiles() -> Vec<Profile> {
    let approved = Profile { n: 5, m: 4, t: 3, approval: true, ..Profile::least(1) };
    let flat = Profile { n: 4, m: 4, t: 4, flat: true, ..Profile::least(1) };
    vec![Profile::least(1), approved, flat, Profile::packed(1)]
}

/// The answers are those of sign, and each online party tells the c_tilde of the signature in the last round alone.
#[test]
fn a_release_tells_the_hash_of_its_signature_and_no_other_answer_tells() {
    for (p, at_once) in profiles().iter().flat_map(|p| [(p, 1), (p, 4)]) {
        let (mut w, mut twin) = (world(p, at_once, 1), world(p, at_once, 1));
        for i in 0..4u8 {
            let (rounds, sig) = sign(&mut w, &[i], true, usize::MAX);
            let (plain, same) = sign(&mut twin, &[i], false, usize::MAX);
            assert!(sig == same && rounds.len() == plain.len());
            assert!(rounds.iter().zip(&plain).all(|(a, b)| a.answers == b.answers));
            let (last, before) = rounds.split_last().unwrap();
            assert!(before.iter().all(|r| r.told.iter().all(Option::is_none)), "{p:?}");
            assert!(last.told.len() == p.t && last.told.iter().all(|c| c.unwrap() == sig[..48]), "{p:?}");
        }
        assert_eq!(w.coordinator.counts.released, 4);
    }
}

/// In place of the reply that brings Release: 0 a Close, 1 a changed reply, 2 the spent Start, 3 the reply.
#[test]
fn a_close_a_refusal_and_a_start_tell_nothing_beside_the_true_reply() {
    let p = Profile::least(1);
    let (whole, sig) = sign(&mut world(&p, 1, 2), b"m", true, usize::MAX);
    let (last, first) =
        (whole.len() - 1, whole.iter().rposition(|r| r.sent.first().map(|b| b[0]) == Some(0)));
    for case in 0..4 {
        let mut w = world(&p, 1, 2);
        sign(&mut w, b"m", true, last);
        let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
        let mut reply = whole[last].sent[0].clone();
        let got = match case {
            0 => vec![CLOSE],
            1 => {
                *reply.last_mut().unwrap() ^= 1;
                reply.clone()
            }
            2 => whole[first.unwrap()].sent[0].clone(),
            _ => reply.clone(),
        };
        let got = w.parties[0].sign_and_tell(Some(&approval), &got).map(|x| x.1.map(|c| c.to_vec()));
        let want = [Ok(None), Err(Abort::Test), Err(Abort::Used), Ok(Some(sig[..48].to_vec()))];
        assert_eq!(got, want[case], "case {case}");
        // The true reply comes too late in each case, and a release is told once.
        let again = w.parties[0].sign_and_tell(Some(&approval), &whole[last].sent[0]);
        assert_eq!(again.err(), Some(Abort::Order));
    }
}

/// A holder that was not online gets the messages of the run, and tells nothing.
#[test]
fn the_messages_of_a_true_run_make_no_other_holder_tell() {
    let p = Profile { n: 4, m: 4, t: 3, fixed: false, ..Profile::least(1) };
    let mut w = world(&p, 1, 3);
    let (rounds, sig) = sign(&mut w, b"m", true, usize::MAX);
    assert!(rounds.last().unwrap().told[0].unwrap() == sig[..48]);
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    for r in rounds.iter().filter(|r| !r.sent.is_empty()) {
        let got = w.parties[3].sign_and_tell(Some(&approval), &r.sent[0]);
        assert!(got.is_err() || got.unwrap().1.is_none());
    }
}
