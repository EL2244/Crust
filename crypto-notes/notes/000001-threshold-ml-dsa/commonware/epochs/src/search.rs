//! The rules of a walk: which answers count, how a turn is entered, and when the search ends.

use crate::rules::{Id, Members, Params, committee};
use chain_core::{client::Client, header::Header};

/// What an answer says, as far as the search reads it.
#[derive(Clone, Copy)]
pub(crate) enum Said {
    /// The sender holds no turn above this height.
    Nothing(u64),
    /// A turn at this height, with its block or without.
    Turn(u64, bool),
    /// Another message.
    Other,
}

/// What becomes of an answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Fate {
    /// It fits the request, and ends the wait.
    Fits,
    /// It is kept as a late turn with its block.
    Held,
    /// It is kept as a late turn with no block.
    Bare,
    /// It is noted as a late word that nothing lies above.
    Noted,
    /// It is dropped.
    Dropped,
}

/// The fate of an answer to a request for the first turn above a height, with its block if `floor` is set.
/// The sender may be the peer that was asked, which may have let a request at this height lapse, or another
/// peer of the walk. The turn whose block is asked for was taken, and must not replace a later one.
pub(crate) fn fate(asked: bool, lapsed: bool, known: bool, above: u64, floor: bool, said: Said) -> Fate {
    match said {
        Said::Nothing(height) if height == above && asked && !lapsed => Fate::Fits,
        Said::Nothing(height) if height == above && known => Fate::Noted,
        Said::Turn(height, block) if asked && height > above && (block || !floor) => Fate::Fits,
        Said::Turn(_, true) if known => Fate::Held,
        Said::Turn(height, _) if known && height.saturating_sub(u64::from(floor)) > above => Fate::Bare,
        _ => Fate::Dropped,
    }
}

/// Moves the client over a turn, if a quorum of its term attests the header and the header names these members.
/// The turn lies above the client's height, and a height follows it.
pub(crate) fn enter<P: Id>(
    client: &mut Client,
    params: &Params,
    header: &Header,
    attestations: &[u8],
    members: &Members<P>,
) -> bool {
    if header.height <= client.height() || header.height == u64::MAX {
        return false;
    }
    match committee(params, members) {
        Some(named) => client.turn(header, attestations, &named.encode()),
        None => false,
    }
}

/// The search for the newest turn among a ring of peers.
pub(crate) struct Search {
    peers: usize,
    /// The times that a peer was passed with nothing new, in all and since the last restart.
    at: usize,
    idle: usize,
    /// A peer has said that nothing lies above the client's height.
    answered: bool,
}

impl Search {
    pub(crate) fn new(peers: usize) -> Self {
        Search { peers, at: 0, idle: 0, answered: false }
    }

    /// The place of the peer to ask.
    pub(crate) fn peer(&self) -> usize {
        self.at % self.peers
    }

    /// The search starts again at the same peer, after a new turn or a vain search for a block.
    pub(crate) fn restart(&mut self) {
        self.idle = 0;
        self.answered = false;
    }

    /// The peer has shown nothing new, and the next one is due. `said` tells whether it has said so, and
    /// `late` whether a late answer has. It gives whether all peers in a row have shown nothing new and
    /// one of them has said so. A late word counts after one more round, in which slower peers may still
    /// show a turn.
    pub(crate) fn passed(&mut self, said: bool, late: bool) -> bool {
        self.at += 1;
        self.idle += 1;
        self.answered = self.answered || said || (late && self.idle >= 2 * self.peers);
        self.answered && self.idle >= self.peers
    }

    /// Whether a round over all peers has just ended.
    pub(crate) fn round(&self) -> bool {
        self.idle.is_multiple_of(self.peers)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use chain_core::{NONE, list, vote};
    use chain_scheme::{Backend, RustCrypto, VoteKey};
    use commonware_utils::ordered::Map;

    #[test]
    fn a_turn_lies_above_the_client_and_below_the_last_height() {
        let keys: Vec<_> = (0..4).map(|i| RustCrypto::generate(&[i; 32])).collect();
        let members = Map::from_iter_dedup((0..4).map(|i| ([i as u8], VoteKey::new(keys[i].1))));
        let (length, refresh, quiet, extra, form) = (2, 0, 1, 0, 0);
        let (distinct, labelled, max_members, max_items, max_payload) = (false, false, 4, 1, 0);
        let params = Params {
            length,
            refresh,
            quiet,
            extra,
            distinct,
            labelled,
            addressed: false,
            form,
            max_members,
            max_items,
            max_payload,
        };
        let named = committee(&params, &members).unwrap();
        let origin = Header { height: 5, parent: NONE, domain: NONE, next: named.digest(), body: NONE };
        for (height, passes) in [(0, false), (5, false), (7, true), (u64::MAX, false)] {
            let turn = Header { height, domain: origin.digest(), ..origin.clone() };
            let mut signed = list::encode_head(4, &[0, 1, 2]).unwrap();
            for (i, (secret, _)) in keys.iter().enumerate().take(3) {
                let body = vote::attestation(height, &turn.digest());
                signed.extend(RustCrypto::sign(secret, &vote::message(&turn.domain, i, &body)));
            }
            let mut client = Client::start(length, &origin, &named.encode()).unwrap();
            assert_eq!(enter(&mut client, &params, &turn, &signed, &members), passes, "{height}");
        }
    }
}
