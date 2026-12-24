//! A fault in a rest that a process keeps, in its share or in the set or key under which it is kept ends the next Open.
//! A key found under another name ends each step.
mod common;

use common::steps::*;
use common::world::ids;
use rime_earned::{Abort, plays};

const FAULT: Option<Why> = Some(Why::Ended(Abort::Fault));
/// The refusal of Open at the first signer, which leaves the credit, or None.
fn opens(d: &mut Desk) -> Option<Why> {
    let (mut states, _, r) = commit(d);
    let credit = d.credit();
    let got = open_one(d, 0, states.remove(0), &r[0]).map_err(why).err();
    assert!(got.is_none() || d.credit() == credit);
    got
}
#[test]
fn open_tests_a_kept_rest_and_share() {
    for at in ALL {
        let d = &mut Desk::new(at, 61);
        assert_eq!(opens(d), None);
        for (which, bits) in (1..10).flat_map(|x| [(x, 1), (x, 1 << 31), (x, 1 << 63)]) {
            // A value of the share has 32 bits.
            let struck = !(bits == 1 << 63 && [3, 4, 9].contains(&which));
            plays::strike_kept(&mut d.nodes[0].p, which, bits);
            assert_eq!(opens(d), if struck { FAULT } else { None }, "{at:?} {which} {bits}");
            plays::strike_kept(&mut d.nodes[0].p, which, bits);
            assert_eq!(opens(d), None);
        }
        plays::strike_kept(&mut d.nodes[0].p, 10, 0);
        assert_eq!(opens(d), FAULT, "{at:?}");
    }
}
#[test]
fn open_tests_the_set_under_which_a_rest_is_kept() {
    for at in ALL {
        // The last signer gives its place to the first party after the first signer that is not in the set.
        let filled = at.1 | ((at.1 & at.1.wrapping_neg()) - 1);
        let exchange = (1 << at.1.ilog2()) | (!filled & (filled + 1));
        let d = &mut Desk::new(at, 62);
        if d.t() == d.row().parties() {
            continue;
        }
        for struck in [false, true] {
            d.restart(0);
            assert_eq!(opens(d), None);
            let other = &mut Desk::new((at.0, at.1 ^ exchange), 63);
            std::mem::swap(&mut d.nodes[0].p, &mut other.nodes[0].p);
            plays::strike_kept(&mut other.nodes[0].p, 0, if struck { exchange } else { 0 });
            assert_eq!(opens(other), if struck { FAULT } else { None }, "{at:?}");
        }
    }
}
#[test]
fn open_tests_the_key_under_which_a_rest_is_kept() {
    for at in ALL {
        let (a, b) = (&mut Desk::new(at, 64), &mut Desk::sized(at, 1, 65, (3, 1, 16)));
        // One process holds both keys, and keeps a rest of each for the same set.
        assert!(a.nodes[0].p.take_up(b.signer(ids(at.1)[0]), DATE));
        for struck in [false, false, true] {
            if struck {
                plays::exchange_kept(&mut a.nodes[0].p);
            }
            assert_eq!(opens(a), if struck { FAULT } else { None }, "{at:?}");
            std::mem::swap(&mut a.nodes[0].p, &mut b.nodes[0].p);
            assert_eq!(opens(b), if struck { FAULT } else { None }, "{at:?}");
            std::mem::swap(&mut a.nodes[0].p, &mut b.nodes[0].p);
        }
    }
}
#[test]
fn open_forms_no_rest_under_another_key() {
    for at in ALL {
        let (a, b) = (&mut Desk::new(at, 66), &Desk::sized(at, 1, 67, (3, 1, 16)));
        assert!(a.nodes[0].p.take_up(b.signer(ids(at.1)[0]), DATE));
        for struck in [true, false] {
            rime_earned::hooks::strike(if struck { 99 } else { 0 });
            assert_eq!(opens(a), if struck { FAULT } else { None }, "{at:?}");
        }
    }
}
#[test]
fn no_step_runs_under_another_key() {
    for at in ALL {
        let (a, b) = (&mut Desk::new(at, 68), &Desk::sized(at, 1, 69, (3, 1, 16)));
        assert!(a.nodes[0].p.take_up(b.signer(ids(at.1)[0]), DATE));
        for struck in [true, false] {
            let want = if struck { FAULT } else { None };
            macro_rules! step {
                ($before:ident, $call:ident) => {
                    let (mut states, _, r) = $before(a);
                    rime_earned::hooks::strike(if struck { 98 } else { 0 });
                    assert_eq!($call(a, states.remove(0), &r[0]).err(), want, "{at:?} {}", stringify!($call));
                    rime_earned::hooks::strike(0);
                };
            }
            let (r, lead) = (a.c.begin(a.set, &[7; 32]).unwrap().1, common::world::LEAD);
            rime_earned::hooks::strike(if struck { 98 } else { 0 });
            let first = a.nodes[0].p.commit(&lead, &[1; 48], &r[0]).err();
            assert_eq!(first, struck.then_some(Abort::Fault), "{at:?}");
            rime_earned::hooks::strike(0);
            step!(commit, at_open);
            step!(open, at_refine);
            step!(refine, at_reveal);
            step!(reveal, at_sign);
            step!(wanted, at_respond);
        }
    }
}
/// Whichever search for the key goes wrong in Reveal, the step ends in a fault or gives the tags of its own key.
#[test]
fn a_step_uses_the_key_that_it_tested() {
    for at in MASKED {
        let (a, b) = (&mut Desk::new(at, 70), &Desk::sized(at, 1, 71, (3, 1, 16)));
        assert!(a.nodes[0].p.take_up(b.signer(ids(at.1)[0]), DATE));
        let (mut n, mut faults) = (0, 0);
        loop {
            let (mut states, session, r) = refine(a);
            rime_earned::hooks::slip_key(n);
            let first = reveal_one(a, 0, states.remove(0), &r[0]).map_err(why);
            let searches = rime_earned::hooks::slip_key(u64::MAX);
            match first {
                Err(end) => {
                    assert_eq!(Some(end), FAULT, "{at:?} {n}");
                    faults += 1;
                }
                Ok(first) => {
                    let others = (1..).zip(states).map(|(l, s)| ok(reveal_one(a, l, s, &r[l])));
                    let (states, replies): (Vec<_>, Vec<_>) = [first].into_iter().chain(others).unzip();
                    each(a, states, &session.revealed(&a.c, &replies).unwrap().1, sign_one);
                }
            }
            if searches <= n {
                break;
            }
            n += 1;
        }
        assert_eq!(faults, 1, "{at:?}");
    }
}
