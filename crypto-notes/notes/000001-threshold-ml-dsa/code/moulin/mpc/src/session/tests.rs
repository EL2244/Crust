//! A party drops its session, and so wipes its secrets, at each kind of end and at no other step.
use std::rc::Rc;

use super::*;
use crate::testing::channels;
use crate::wire::{Field, write_values};

/// A session that goes on for one more round, ends or aborts, as its context says. It holds a counted handle.
struct Probe {
    channel: Channel,
    _held: Rc<()>,
}

fn one_value() -> Round {
    Round::new(vec![Field::values(1)], vec![write_values(&[Fp::ONE])])
}

impl Session for Probe {
    type Context = u8;
    type AtParty = ();
    type AtCoordinator = ();

    fn channel(&mut self) -> &mut Channel {
        &mut self.channel
    }

    fn served(&self, next: &u8) -> bool {
        *next != 4
    }

    fn step(&mut self, next: &u8, _: Landed) -> Result<Next, Abort> {
        match next {
            0 => Ok(Next::Round(one_value())),
            1 => Ok(Next::Last(one_value())),
            2 => Ok(Next::Done),
            _ => Err(Abort::Opening),
        }
    }

    fn hand_out(&self, _: &[u64]) -> Vec<Vec<Fp>> {
        Vec::new()
    }

    fn party_result(&mut self) -> Result<(), Abort> {
        Ok(())
    }

    fn coordinator_result(&mut self) -> Result<(), Abort> {
        Ok(())
    }
}

#[test]
fn a_party_drops_its_session_at_each_end() {
    let reply = write_values(&[Fp::ONE]);
    let kept = |next: u8, reply: &[u8]| {
        let held = Rc::new(());
        let probe = Probe { channel: channels(2).swap_remove(0), _held: held.clone() };
        let mut party = Party::begin(probe, one_value()).unwrap().0;
        let _ = party.round(&next, reply);
        Rc::strong_count(&held) == 2
    };
    assert!(kept(0, &reply), "a session that goes on is kept");
    assert!(!kept(1, &reply), "after a last message");
    assert!(!kept(2, &reply), "after its end");
    assert!(!kept(3, &reply), "after a failed check of the session");
    assert!(!kept(0, &reply[1..]), "after a reply of the wrong form");
    assert!(kept(4, &reply[1..]), "on a context that does not serve, whatever came");
}

#[test]
fn a_context_that_does_not_serve_changes_nothing() {
    let (reply, probe) =
        (write_values(&[Fp::ONE]), Probe { channel: channels(2).swap_remove(0), _held: Rc::new(()) });
    let mut party = Party::begin(probe, one_value()).unwrap().0;
    assert_eq!(party.round(&4, &reply).err(), Some(Abort::Task));
    assert!(matches!(party.round(&1, &reply), Ok(Step::Last(_))));
    assert_eq!(party.round(&4, &reply).err(), Some(Abort::OutOfTurn));
}
