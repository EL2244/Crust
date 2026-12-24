//! A fault in the pair keys or in the row ends each step before its reply.
mod common;

use common::steps::*;
use common::world::{LIMITS, NOW, ids};
use rime_earned::groups::probe::{bend_names, bend_seat};
use rime_earned::units::session::{reseal, sound, spoil, spoil_row, swap_secret};
use rime_earned::{Abort, Host, Parties, Process, Signer, hooks, plays};

const FAULT: Why = Why::Ended(Abort::Fault);
/// A desk on which a response costs nothing, so that a new process can answer.
fn desk(at: (u8, Parties), test: u64) -> Desk {
    let k = Desk::new(at, test).size.0;
    Desk::sized(at, 0, test, (k, 0, 16))
}
/// A process at the seat of the signer at a place, on a key that a change has struck.
fn twin(d: &Desk, place: usize, change: impl Fn(&mut Signer)) -> Process {
    let i = ids(d.set)[place];
    let mut s = d.signer(i);
    change(&mut s);
    let mut p = Process::new(&[i as u8; 32], &[place as u8 + 1; 32]);
    p.admit(&LEAD);
    assert!(p.take_up(s, DATE));
    p
}
/// Runs a step of the first signer on the memory of a twin, whose fault shows only once the step reads keys of pairs.
fn after<S>(before: fn(&mut Desk) -> Step<S>, step: Run<S>, change: fn(&[u8]) -> Vec<u8>, or: Option<Why>) {
    for at in MASKED {
        let d = &mut desk(at, 40);
        for fault in (0..).map(|x: usize| x.checked_sub(1)) {
            if fault.is_some_and(|x| !spoil(&mut d.signer(ids(at.1)[0]), x)) {
                assert!(fault > Some(4));
                break;
            }
            let (mut states, _, requests) = before(d);
            let p = twin(d, 0, |s| assert!(fault.is_none_or(|x| spoil(s, x))));
            let sound = std::mem::replace(&mut d.nodes[0].p, p);
            hooks::blind_until_pair();
            let got = step(d, states.remove(0), &change(&requests[0])).err();
            assert_eq!(got, if fault.is_some() { Some(FAULT) } else { or.clone() }, "{at:?} {fault:?}");
            d.nodes[0].p = sound;
        }
    }
}
/// Runs a step of the first signer on a row that has changed in memory.
fn bent<S>(before: fn(&mut Desk) -> Step<S>, step: Run<S>, on: &[(u8, Parties)], faults: &[usize]) {
    for &at in on {
        let d = &mut desk(at, 41);
        for &fault in faults {
            let (mut states, _, requests) = before(d);
            let p = twin(d, 0, |s| spoil_row(s, fault));
            let sound = std::mem::replace(&mut d.nodes[0].p, p);
            assert_eq!(step(d, states.remove(0), &requests[0]).err(), Some(FAULT), "{at:?} {fault}");
            d.nodes[0].p = sound;
        }
    }
}

#[test]
fn refine_tests_keys_and_row_before_it_reads_the_row() {
    for at in MASKED {
        let d = &mut desk(at, 42);
        for fault in [None, Some(0), Some(4)] {
            let (mut states, _, r) = open(d);
            let p = twin(d, 0, |s| assert!(fault.is_none_or(|x| spoil(s, x))));
            let sound = std::mem::replace(&mut d.nodes[0].p, p);
            assert_eq!(at_refine(d, states.remove(0), &r[0]).err(), fault.map(|_| FAULT));
            d.nodes[0].p = sound;
        }
    }
    bent(open, at_refine, &MASKED, &[0, 1, 2, 3]);
    bent(open, at_refine, &ALL[..2], &[0, 1]);
}
#[test]
fn reveal_tests_keys_and_row() {
    after(refine, at_reveal, <[u8]>::to_vec, None);
    bent(refine, at_reveal, &MASKED, &[2, 3]);
    bent(refine, at_reveal, &MASKED[..2], &[0]);
}
#[test]
fn sign_tests_keys_and_row_also_beside_a_false_tag() {
    after(reveal, at_sign, <[u8]>::to_vec, None);
    after(reveal, at_sign, |r| flipped(r, r.len() - 1), Some(NOBODY));
    bent(reveal, at_sign, &MASKED, &[2, 3]);
}
#[test]
fn respond_tests_keys_and_row() {
    after(wanted, at_respond, <[u8]>::to_vec, None);
    bent(wanted, at_respond, &MASKED, &[2, 3]);
}
#[test]
fn respond_sends_no_bare_response_when_the_kind_turns() {
    bent(wanted, at_respond, &MASKED[..2], &[0]);
    // The same where the kind turns behind the first test of the step.
    let late: Run<_> = |d, s, r| {
        hooks::blind_once();
        at_respond(d, s, r)
    };
    bent(wanted, late, &MASKED[..2], &[0]);
    // Under the kind of small groups the masks would go toward the parties below the signers.
    bent(wanted, at_respond, &MASKED[..1], &[1]);
}
/// Runs a step of the first signer, whose secret reads as that of a fixed set, with pair keys of zeros.
fn as_fixed<S>(before: fn(&mut Desk) -> Step<S>, step: Run<S>) {
    let fixed = Desk::new(ALL[0], 46);
    for at in MASKED {
        let d = &mut desk(at, 46);
        let (mut states, _, requests) = before(d);
        d.nodes[0].p = twin(d, 0, |s| swap_secret(s, fixed.signer(0)));
        assert_eq!(step(d, states.remove(0), &requests[0]).err(), Some(FAULT), "{at:?}");
    }
}
#[test]
fn no_step_runs_when_the_kind_of_the_secret_turns() {
    as_fixed(open, at_refine);
    as_fixed(refine, at_reveal);
    as_fixed(reveal, at_sign);
    as_fixed(wanted, at_respond);
}
#[test]
fn a_fault_goes_before_a_short_mask() {
    let d = &mut desk(MASKED[2], 43);
    for fault in [false, true] {
        let (mut states, _, r) = wanted(d);
        let p = twin(d, 0, |s| assert!(!fault || spoil(s, 4)));
        let sound = std::mem::replace(&mut d.nodes[0].p, p);
        hooks::blind_until_pair();
        hooks::fail_draw(0);
        assert_eq!(at_respond(d, states.remove(0), &r[0]).err(), Some(if fault { FAULT } else { NOBODY }));
        d.nodes[0].p = sound;
    }
}
#[test]
fn the_test_reads_the_number_and_the_name_of_the_group() {
    for at in MASKED {
        let d = Desk::new(at, 44);
        for which in 0..3 {
            let mut s = d.signer(ids(at.1)[0]);
            bend_seat(&mut s, which);
            assert_eq!(sound(&s), which == 2);
        }
    }
}
#[test]
fn a_piece_serves_a_row_of_its_kind_alone() {
    let d = Desk::new(ALL[0], 46);
    for fault in [false, true] {
        let mut s = d.signer(0);
        if fault {
            spoil_row(&mut s, 0);
        }
        reseal(&mut s);
        assert_eq!(sound(&s), !fault);
    }
}
#[test]
fn a_fault_in_both_copies_of_the_number_or_the_name_shows() {
    for at in MASKED {
        let d = Desk::new(at, 45);
        for which in 0..3 {
            let mut s = d.signer(1);
            bend_seat(&mut s, which);
            match which {
                0 => assert!(spoil(&mut s, 3)),
                1 => bend_names(&mut s, 2),
                _ => (),
            }
            let set = (1 << d.t()) - 1;
            assert_eq!((sound(&s), plays::forms(&s, set)), (which == 2, which == 2), "{at:?} {which}");
        }
    }
}
type Strike = Box<dyn Fn(&mut Signer)>;
/// Keys and rows that a fault has struck, after a sound key.
fn struck(at: (u8, Parties)) -> Vec<Strike> {
    let mut all: Vec<Strike> = vec![Box::new(|_| ())];
    for x in 0..if MASKED.contains(&at) { 4 } else { 2 } {
        all.push(Box::new(move |s| spoil_row(s, x)));
    }
    for x in [0, 1, 2, 4].into_iter().filter(|_| MASKED.contains(&at)) {
        all.push(Box::new(move |s| assert!(spoil(s, x))));
    }
    all
}
/// A request that is cut to its head meets the test first.
fn first<S>(before: fn(&mut Desk) -> Step<S>, step: Run<S>) {
    for at in ALL {
        let d = &mut desk(at, 47);
        for (a, fault) in struck(at).iter().enumerate() {
            let (mut states, _, r) = before(d);
            let p = twin(d, 0, fault);
            let sound = std::mem::replace(&mut d.nodes[0].p, p);
            let got = step(d, states.remove(0), &r[0][..HEAD]).err();
            assert_eq!(got, Some(if a > 0 { FAULT } else { MALFORMED }), "{at:?} {a}");
            d.nodes[0].p = sound;
        }
    }
}
#[test]
fn each_step_tests_keys_and_row_before_it_reads_its_request() {
    first(commit, at_open);
    first(open, at_refine);
    first(refine, at_reveal);
    first(reveal, at_sign);
    first(wanted, at_respond);
}
#[test]
fn commit_tests_keys_and_row_and_a_host_then_ends() {
    for at in ALL {
        let d = desk(at, 48);
        let (i, r) = (ids(at.1)[0], d.c.begin(d.set, &[1; 32]).unwrap().1);
        for (a, fault) in struck(at).iter().enumerate() {
            let got = twin(&d, 0, fault).commit(&LEAD, &[2; 48], &r[0]).err();
            assert_eq!(got, (a > 0).then_some(Abort::Fault), "{at:?} {a}");
            let (mut s, mut host) = (d.signer(i), Host::new(&[0; 32], &[9; 32], LIMITS));
            fault(&mut s);
            assert!(
                host.take_up(s, 1) && host.admit(&LEAD).is_ok() && host.grant(&LEAD, &d.gid(), 99).is_ok()
            );
            assert_eq!(host.request(&LEAD, &[0; 48], NOW, &r[0]).err(), Some(Abort::Refused));
            assert!(!host.ended());
            assert_eq!(host.request(&LEAD, &[2; 48], NOW, &r[0]).err(), got);
            assert_eq!(host.ended(), a > 0);
        }
    }
}
