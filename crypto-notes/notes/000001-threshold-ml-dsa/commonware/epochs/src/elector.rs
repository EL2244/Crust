//! Leaders in turn.

use commonware_consensus::{
    simplex::elector::{Config, Elector, Scheduled, Terms},
    types::Round,
};
use commonware_cryptography::certificate::Scheme;
use commonware_utils::{Participant, ordered::Set};

/// Members lead in the order of their indices, from a place that moves by one with each epoch. The
/// leader of an epoch's first view leads the second too. A fresh engine skips a leader that it has
/// not heard yet, and by the third view it has heard each member that is on time.
#[derive(Clone, Debug, Default)]
pub struct InTurn {
    members: u64,
}

/// The place of the leader of a view.
fn leader(members: u64, epoch: u64, view: u64) -> u32 {
    ((epoch % members + view.max(2) % members) % members) as u32
}

impl<S: Scheme> Config<S> for InTurn {
    type Elector = Self;

    fn build(self, participants: &Set<S::PublicKey>) -> Self {
        assert!(!participants.is_empty(), "a committee has members");
        InTurn { members: participants.len() as u64 }
    }
}

impl<S: Scheme> Elector<S> for InTurn {
    type Mode = Scheduled;

    fn terms(&self) -> Terms {
        Terms::rotating()
    }

    fn elect(&self, round: Round, _: ()) -> Participant {
        Participant::new(leader(self.members, round.epoch().get(), round.view().get()))
    }
}
