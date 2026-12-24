//! A fault in the public values of a group ends Open before its reply.
mod common;

use common::steps::*;
use common::world::ids;
use rime_earned::units::session::{sound, spoil, spoil_row};
use rime_earned::{Abort, Process, Signer, plays};

const FAULT: Why = Why::Ended(Abort::Fault);
/// Open at the first signer, on the memory of a new process whose key a change has struck after its Commit.
fn opened(d: &mut Desk, change: impl Fn(&mut Signer)) -> Option<Why> {
    let (i, (mut states, _, r)) = (ids(d.set)[0], commit(d));
    let mut s = d.signer(i);
    change(&mut s);
    let mut p = Process::new(&[i as u8; 32], &[1; 32]);
    p.admit(&LEAD);
    assert!(p.take_up(s, DATE));
    let sound = std::mem::replace(&mut d.nodes[0].p, p);
    let got = at_open(d, states.remove(0), &r[0]).err();
    d.nodes[0].p = sound;
    got
}

#[test]
fn open_tests_the_public_values_of_the_group() {
    for at in ALL {
        let d = &mut Desk::new(at, 60);
        for which in 0..20 {
            let got = opened(d, |s| assert_eq!(plays::strike_group(plays::group_of(s), which), which < 19));
            assert_eq!(got, (which < 19).then_some(FAULT), "{at:?} {which}");
        }
    }
}
#[test]
fn a_fixed_set_tests_its_key_its_row_and_its_piece() {
    for &at in &ALL[..2] {
        let d = &mut Desk::new(at, 61);
        for which in 0..7 {
            assert_eq!(opened(d, |s| assert_eq!(spoil(s, which), which < 6)), (which < 6).then_some(FAULT));
            let mut s = d.signer(0);
            spoil(&mut s, which);
            assert_eq!(sound(&s), ![0, 1, 4].contains(&which), "{which}");
        }
        assert_eq!(opened(d, |s| spoil_row(s, 3)), Some(FAULT));
        for which in 0..3 {
            let mut s = d.signer(0);
            rime_earned::groups::probe::bend_seat(&mut s, which);
            assert_eq!(sound(&s), which == 2);
        }
        for which in 2..4 {
            let mut s = d.signer(0);
            spoil_row(&mut s, which);
            assert!(!sound(&s));
        }
    }
}
/// The kept sum comes from a second forming, so a fault in the first one is seen where a group is made.
#[test]
fn a_group_is_formed_twice() {
    use common::Keys;
    use rime_earned::{fixed_set, groups, pieces};
    let (Keys::Fixed(a), Keys::Pieces(b), Keys::Dealt(c)) = (keys(201, 0), keys(204, 0), keys(205, 0)) else {
        panic!("three kinds")
    };
    for which in 40..43 {
        rime_earned::hooks::strike_new_groups(Some(which));
        let got = [
            fixed_set::group(&a.description, &a.data).err(),
            fixed_set::recover(&a.seeds[0], &a.description, &a.data).err(),
            pieces::group(&b.description, &b.record, &b.first, &b.signatures).err(),
            groups::group(&c.description, &c.kid, &c.record).err(),
        ];
        rime_earned::hooks::strike_new_groups(None);
        assert_eq!(got, [(which < 42).then_some(Abort::Fault); 4], "{which}");
    }
}
