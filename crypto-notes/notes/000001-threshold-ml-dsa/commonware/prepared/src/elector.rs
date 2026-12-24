//! Leaders from the seed in a certificate.

use crate::fields::{Fields, Opened};
use crate::votes;
use chain_seeded::{Half, Pair, pair};
use commonware_consensus::{
    simplex::elector::{Config, Dynamic, Elector, Terms},
    types::{Participant, Round},
};
use commonware_utils::ordered::Set;

/// The leader that a seed names among `n` members. The bias is below 2^-120.
pub fn leader(seed: &[u8; 32], n: u32) -> Participant {
    Participant::new(votes::drawn(seed, n))
}

/// Elects by the seed of the view before, and in turn where that view has none: at the first view
/// of an epoch, past the last spare row, and in an epoch with no table.
#[derive(Clone, Default)]
pub struct FromTable(Opened);

impl FromTable {
    /// Consensus elects on certificates that passed, also on those that it reads from its journal
    /// after a restart. So the elector notes what they opened, which changes no leader. The default
    /// shares its notes with nobody, and serves chains whose blocks show no seeds.
    pub const fn new(opened: Opened) -> Self {
        Self(opened)
    }
}

/// [`FromTable`] for a committee of a given size.
#[derive(Clone)]
pub struct FromTableElector {
    members: u32,
    opened: Opened,
}

impl<M: Half, const H: usize> Config<Pair<M, Fields<M::PublicKey, H>>> for FromTable {
    type Elector = FromTableElector;

    fn build(self, participants: &Set<M::PublicKey>) -> FromTableElector {
        match u32::try_from(participants.len()) {
            Ok(members @ 1..) => FromTableElector { members, opened: self.0 },
            _ => panic!("a table serves 1 to u32::MAX members"),
        }
    }
}

impl<M: Half, const H: usize> Elector<Pair<M, Fields<M::PublicKey, H>>> for FromTableElector {
    type Mode = Dynamic;

    fn terms(&self) -> Terms {
        Terms::rotating()
    }

    fn elect(
        &self,
        round: Round,
        certificate: Option<&pair::Certificate<M, Fields<M::PublicKey, H>>>,
    ) -> Participant {
        let seed = certificate.and_then(|certificate| certificate.side.seed);
        if let (Some(certificate), Some(seed), Some(before)) = (certificate, seed, round.view().previous()) {
            self.opened.put(Round::new(round.epoch(), before), seed, &certificate.side.tail);
        }
        Participant::new(votes::elect(round.epoch().get(), round.view().get(), &seed, self.members))
    }
}
