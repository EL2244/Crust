//! A fault in the set of a state ends each step after Open, with no charge.
mod common;

use common::steps::*;
use common::world::ids;
use rime_earned::{Abort, Parties, hooks, plays};

/// The set and its second copy: both sound, both changed alike (no set, or the own party, another or a stranger taken out,
/// put in or exchanged), and one of them with a party in the place of another or a high place changed.
fn sets(set: Parties) -> Vec<(Parties, Parties)> {
    let (own, next, more, far) = (1 << ids(set)[0], 1 << ids(set)[1], !set & (set + 1), 1 << 40);
    let alike = [set, 0, set ^ own, set ^ next, set ^ more, set ^ own ^ more, set ^ far, set ^ next ^ far];
    let apart =
        [(set ^ next ^ more, set), (set, set ^ next ^ more), (set, set ^ far), (set, set ^ 1 << set.ilog2())];
    alike.map(|x| (x, x)).into_iter().chain(apart).collect()
}
/// Runs a step of the first signer on a state whose set has changed in memory.
fn reseated<S>(before: fn(&mut Desk) -> Step<S>, reset: fn(&mut S, Parties, Parties), step: Run<S>) {
    for at in ALL {
        let d = &mut Desk::new(at, 43);
        for (set, copy) in sets(at.1) {
            let (mut states, _, r) = before(d);
            reset(&mut states[0], set, copy);
            let sound = set == at.1 && copy == set;
            let credit = d.credit();
            let got = step(d, states.remove(0), &r[0]).err();
            assert_eq!(got, (!sound).then_some(Why::Ended(Abort::Fault)), "{at:?} {set:b}");
            assert!(sound || d.credit() == credit);
        }
    }
}
#[test]
fn refine_tests_the_set_of_its_state() {
    reseated(open, plays::reset_opened, at_refine);
}
#[test]
fn reveal_tests_the_set_of_its_state() {
    reseated(refine, plays::reset_refined, at_reveal);
}
#[test]
fn sign_tests_the_set_of_its_state() {
    reseated(reveal, plays::reset_revealed, at_sign);
}
#[test]
fn respond_tests_the_set_of_its_state() {
    reseated(wanted, plays::reset_flagged, at_respond);
}
/// An exchange of a co-signer for a party outside the set, or its loss where all parties sign.
fn exchange(d: &Desk) -> Parties {
    let more = !d.set & (d.set + 1);
    1 << ids(d.set)[1] | if more >> d.row().parties() == 0 { more } else { 0 }
}
#[test]
fn refine_and_sign_hand_on_the_second_copy_of_open() {
    for at in ALL {
        let d = &mut Desk::new(at, 44);
        for bits in [0, exchange(d)] {
            let want = Some(if bits == 0 { MALFORMED } else { Why::Ended(Abort::Fault) });
            let (mut states, _, r) = open(d);
            hooks::slip_set(3, bits);
            let s = ok(refine_one(d, 0, states.remove(0), &r[0])).0;
            let head = [&[4], &s.handle()[..], &[0; 8]].concat();
            assert_eq!(at_reveal(d, s, &head).err(), want);
            let (mut states, _, r) = reveal(d);
            hooks::slip_set(5, bits);
            let s = ok(sign_one(d, 0, states.remove(0), &r[0])).0;
            let head = ask(&s, &[]);
            assert_eq!(at_respond(d, s, &head).err(), want);
        }
    }
}
#[test]
fn respond_tests_the_parties_of_its_masks() {
    for at in MASKED {
        let d = &mut Desk::new(at, 45);
        for bits in [0, exchange(d), 1 << ids(d.set)[1]] {
            let (mut states, _, r) = wanted(d);
            let credit = d.credit();
            hooks::slip_set(6, bits);
            let got = at_respond(d, states.remove(0), &r[0]).err();
            assert_eq!(got, (bits != 0).then_some(Why::Ended(Abort::Fault)), "{bits:b}");
            assert!(bits == 0 || d.credit() == credit);
        }
    }
}
#[test]
fn a_fault_in_the_parties_of_the_masks_goes_before_a_short_mask() {
    let d = &mut Desk::new(MASKED[2], 48);
    for bits in [0, exchange(d)] {
        let (mut states, _, r) = wanted(d);
        hooks::slip_set(6, bits);
        hooks::fail_draw(0);
        let got = at_respond(d, states.remove(0), &r[0]).err();
        assert_eq!(got, Some(if bits == 0 { NOBODY } else { Why::Ended(Abort::Fault) }));
    }
}
