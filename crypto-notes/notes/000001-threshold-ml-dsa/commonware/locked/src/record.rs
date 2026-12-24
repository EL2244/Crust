//! What blocks record, which blocks are locked, and what a node keeps and erases as blocks become final.

use crate::maps::keep;
use crate::session::{members, note};
use bytes::Bytes;
use chain_core::{
    DIGEST, Digest,
    bytes::{get_digest, get_u64},
    committee::{Committee, faults, quorum},
    header::{Header, domain_after, epoch, is_last},
    list,
};
use freshet::{Carded, PK_LEN, Setting, Table, Terms, card::statement, members::retirement};
use std::{collections::BTreeMap, sync::Arc};
use zeroize::Zeroizing;

pub(crate) const NOTHING: u8 = 0;
pub(crate) const CARD: u8 = 1;
pub(crate) const RETIREMENT: u8 = 2;

/// The digest of a table.
type Tab = freshet::Digest;

/// The most bytes of the head of a payload.
pub fn max_record(members: usize) -> usize {
    1 + 64 + 15 + 56 + 16 * PK_LEN + list::size(members, quorum(members))
}

/// The digest of the table at the head of a card.
pub(crate) fn tab_of(card: &[u8]) -> Option<Tab> {
    if card.len() < 64 {
        return None;
    }
    let mut tab = [0; 64];
    tab.copy_from_slice(&card[..64]);
    Some(tab)
}

/// Tests that a card serves this epoch from view 1 on, and that `count` members of the term vouch for it. It gives
/// the length of the card without its list and with it.
pub fn vouched(
    committee: &Committee,
    domain: &Digest,
    epoch: u64,
    count: usize,
    card: &[u8],
) -> Option<(usize, usize)> {
    let setting = Setting::new(committee.size()).ok()?;
    let (terms, at) = Terms::decode(&setting, card, 64).ok()?;
    let end = at + setting.list_len(count);
    let body = statement(&members(&setting, committee, domain)?, &tab_of(card)?, &terms);
    let named = terms.note == note(domain, epoch) && terms.first == 1 && count > setting.f;
    if named && end <= card.len() && list::check(committee, domain, &body, count, &card[at..end]) {
        Some((at, end))
    } else {
        None
    }
}

/// The epoch in the note of a recorded card.
pub(crate) fn served(card: &[u8]) -> Option<u64> {
    if card.len() < 73 + DIGEST { None } else { Some(get_u64(card, 65 + DIGEST)) }
}

/// What the blocks up to some height have recorded. Cards are kept without their lists, and are empty if absent.
#[derive(Clone, PartialEq)]
pub(crate) struct Board {
    pub running: Bytes,
    pub retired: bool,
    pub next: Bytes,
}

impl Board {
    pub fn empty() -> Self {
        Board { running: Bytes::new(), retired: false, next: Bytes::new() }
    }

    fn carded(&self, committee: &Committee, domain: &Digest, at: u64, card: &[u8]) -> Option<Board> {
        let (head, _) = vouched(committee, domain, at + 1, quorum(committee.size()), card)?;
        Some(Board { next: Bytes::copy_from_slice(&card[..head]), ..self.clone() })
    }

    fn ended(&self, committee: &Committee, domain: &Digest, calls: &[u8]) -> Option<Board> {
        let n = committee.size();
        let (count, body) = (faults(n) + 1, retirement(&tab_of(&self.running)?));
        let size = list::size(n, count);
        if size <= calls.len() && list::check(committee, domain, &body, count, &calls[..size]) {
            Some(Board { retired: true, ..self.clone() })
        } else {
            None
        }
    }

    /// The board after a block that is not the last of its epoch.
    pub fn apply(&self, committee: &Committee, domain: &Digest, at: u64, payload: &[u8]) -> Option<Board> {
        if payload.is_empty() {
            None
        } else if payload[0] == NOTHING {
            Some(self.clone())
        } else if payload[0] == CARD && self.next.is_empty() {
            self.carded(committee, domain, at, &payload[1..])
        } else if payload[0] == RETIREMENT && !self.running.is_empty() && !self.retired {
            self.ended(committee, domain, &payload[1..])
        } else {
            None
        }
    }

    /// The board after a block on this one, and whether the block is locked.
    pub fn after(
        &self,
        length: u64,
        committee: &Committee,
        header: &Header,
        payload: &[u8],
    ) -> Option<(Board, bool)> {
        if !is_last(length, header.height) {
            let board = self.apply(committee, &header.domain, epoch(length, header.height), payload)?;
            let locked = !board.running.is_empty() && !board.retired;
            Some((board, locked))
        } else if payload.is_empty() || payload[0] != NOTHING {
            None
        } else if header.is_turn() {
            Some((Board::empty(), false))
        } else {
            Some((Board { running: self.next.clone(), ..Board::empty() }, false))
        }
    }

    /// The record of this kind, if the desk offers one that is empty or that a block on this board may hold.
    fn offer(
        &self,
        committee: Option<&Committee>,
        domain: &Digest,
        at: u64,
        kind: u8,
        offer: Option<&Bytes>,
    ) -> Option<Vec<u8>> {
        let mut record = Vec::new();
        record.push(kind);
        record.extend_from_slice(offer?);
        if record.len() == 1 || self.apply(committee?, domain, at, &record).is_some() {
            Some(record)
        } else {
            None
        }
    }
}

/// The height of a block, with the boards before and after it.
pub(crate) type Stored = (u64, Board, Board);

/// Whether what the store holds is of the epoch after this height, and at most one block ahead.
pub(crate) fn fits(length: u64, height: u64, stored: u64) -> bool {
    stored + 1 >= epoch(length, height + 1) * length && stored <= height + 1
}

/// The stored height, and the board after the block of this height.
pub(crate) fn found(height: u64, stored: Option<Stored>) -> (u64, Board) {
    match stored {
        Some((at, before, after)) => (at, if at > height { before } else { after }),
        None => (height, Board::empty()),
    }
}

struct After {
    height: u64,
    board: Board,
    locked: bool,
}

/// What follows when a block is final.
pub(crate) struct Settled {
    /// The table that is newly recorded for the epoch after the next height's.
    pub recorded: Option<Tab>,
    /// The running session is newly retired.
    pub retired: bool,
    /// All sessions are erased.
    pub turn: bool,
    /// The boards before and after the block go to the store.
    pub write: Option<(Board, Board)>,
}

/// What a node knows of the records.
pub(crate) struct Records {
    blocks: BTreeMap<Digest, After>,
    /// The committee that votes on the block after the newest final one, for proposals.
    committee: Option<Committee>,
    /// The cards of the newest epochs.
    cards: BTreeMap<u64, Bytes>,
    /// The height of the newest board on disk, and the board after the newest block taken as final.
    stored: (u64, Board),
    /// The epoch for which the node has asked to retire.
    asked: Option<u64>,
}

impl Records {
    /// The records at the start, with the cards of the stored boards.
    pub fn new(stored: &Option<Stored>) -> Self {
        let (blocks, cards) = (BTreeMap::new(), BTreeMap::new());
        let mut records =
            Records { blocks, committee: None, cards, stored: (0, Board::empty()), asked: None };
        if let Some((_, before, after)) = stored {
            records.recall(&before.running);
            records.recall(&before.next);
            records.recall(&after.running);
            records.recall(&after.next);
        }
        records
    }

    fn recall(&mut self, card: &Bytes) {
        if let Some(epoch) = served(card) {
            self.cards.insert(epoch, card.clone());
        }
    }

    pub fn card(&self, epoch: u64) -> Option<Bytes> {
        Some(self.cards.get(&epoch)?.clone())
    }

    /// Drops the cards of a store that does not fit the chain.
    pub fn forget(&mut self) {
        self.cards.clear();
    }

    /// Whether no final block records a card for the next epoch.
    pub fn open(&self) -> bool {
        self.stored.1.next.is_empty()
    }

    pub fn tested(&self, digest: &Digest) -> bool {
        self.blocks.contains_key(digest)
    }

    /// The board after a tested block.
    pub fn board(&self, digest: &Digest) -> Option<Board> {
        Some(self.blocks.get(digest)?.board.clone())
    }

    pub fn note(&mut self, digest: &Digest, height: u64, board: Board, locked: bool) {
        self.blocks.insert(*digest, After { height, board, locked });
    }

    /// Whether the payload of a proposal names a block that was tested and is locked.
    pub fn locked(&self, payload: &[u8]) -> bool {
        if payload.len() != DIGEST {
            return false;
        }
        match self.blocks.get(&get_digest(payload, 0)) {
            Some(after) => after.locked,
            None => false,
        }
    }

    /// Whether the node is to call for a retirement now. It calls once in an epoch.
    pub fn stalled(&mut self, epoch: u64) -> bool {
        if self.stored.1.retired {
            return false;
        }
        let first = self.asked != Some(epoch);
        self.asked = Some(epoch);
        first
    }

    /// The record for a block on a tested parent: a retirement, else a card, else nothing.
    pub fn build(
        &self,
        length: u64,
        parent: &Header,
        retirements: &BTreeMap<u64, Bytes>,
        cards: &BTreeMap<u64, Bytes>,
    ) -> Option<Vec<u8>> {
        let height = parent.height + 1;
        let board = &self.blocks.get(&parent.digest())?.board;
        let (at, domain) = (epoch(length, height), domain_after(parent));
        let committee = if is_last(length, height) { None } else { self.committee.as_ref() };
        if let Some(record) = board.offer(committee, &domain, at, RETIREMENT, retirements.get(&at)) {
            return Some(record);
        }
        if let Some(record) = board.offer(committee, &domain, at, CARD, cards.get(&(at + 1))) {
            return Some(record);
        }
        Some([NOTHING].to_vec())
    }

    /// Keeps this block and those above its height.
    fn prune(&mut self, digest: &Digest, height: u64) {
        let mut old = Vec::new();
        for (held, after) in self.blocks.iter() {
            if after.height <= height && held != digest {
                old.push(*held);
            }
        }
        remove(&mut self.blocks, &old);
    }

    /// A tested block is final.
    pub fn finalized(
        &mut self,
        length: u64,
        header: &Header,
        digest: &Digest,
        committee: &Committee,
    ) -> Settled {
        let height = header.height;
        let (at, board) = (epoch(length, height + 1), self.blocks[digest].board.clone());
        self.prune(digest, height);
        self.committee = Some(committee.clone());
        if board.running.is_empty() {
            self.cards.remove(&at);
        } else {
            self.cards.insert(at, board.running.clone());
        }
        keep(&mut self.cards, at.saturating_sub(2), None);
        let recorded = if self.open() { tab_of(&board.next) } else { None };
        let retired = board.retired && !self.stored.1.retired;
        // A block may come again after a crash, so the store keeps the board before it too. Each last block is
        // noted, so that a board from another time shows.
        let before = std::mem::replace(&mut self.stored.1, board.clone());
        let kept = height <= self.stored.0 || (before == board && !is_last(length, height));
        if !kept {
            self.stored.0 = height;
        }
        Settled {
            recorded,
            retired,
            turn: header.is_turn(),
            write: if kept { None } else { Some((before, board)) },
        }
    }

    /// The node goes on from the block with this digest and height, in the epoch running, with what was found.
    pub fn resume(
        &mut self,
        digest: &Digest,
        height: u64,
        running: u64,
        (at, board): (u64, Board),
        committee: Committee,
    ) {
        keep(&mut self.cards, 0, Some(running));
        if !board.running.is_empty() {
            self.cards.insert(running, board.running.clone());
        }
        self.stored = (at, board.clone());
        self.committee = Some(committee);
        self.note(digest, height, board, false);
    }
}

fn remove(blocks: &mut BTreeMap<Digest, After>, old: &[Digest]) {
    for k in 0..old.len() {
        blocks.remove(&old[k]);
    }
}

/// The keys of a recorded card, if it names this term and epoch.
pub(crate) fn recorded(n: usize, domain: &Digest, epoch: u64, card: &[u8]) -> Option<(Setting, Carded)> {
    let setting = Setting::new(n).ok()?;
    let (carded, _) = Carded::read(&setting, card).ok()?;
    if carded.terms.note == note(domain, epoch) { Some((setting, carded)) } else { None }
}

/// The place of the first kept session on this table.
pub(crate) fn find(kept: &[(Arc<Table>, Zeroizing<Vec<u8>>)], tab: &Tab) -> Option<usize> {
    let mut at = 0;
    while at < kept.len() && kept[at].0.tab != *tab {
        at += 1;
    }
    if at < kept.len() { Some(at) } else { None }
}

/// The epoch below which a node erases its sessions when it enters epoch at. A node with no vote key keeps none.
pub(crate) fn below(at: u64, signs: bool, served: bool) -> u64 {
    if signs { at + u64::from(!served) } else { u64::MAX }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{client::Keys, mocks::Dealt};
    use chain_scheme::{Plain, mocks::parties};
    use commonware_utils::test_rng;

    #[test]
    fn records_and_cards_pass_only_as_the_rules_say() {
        let fixture = parties::<Plain, _>(&mut test_rng(), b"chain", 4).0;
        let voters = fixture.verifier.voters();
        let (committee, domain) = (voters.committee(), voters.domain());
        let list = |count: usize, body: &[u8]| {
            let signatures = fixture.schemes.iter().filter_map(|party| party.sign(body));
            voters.assemble(count, signatures).unwrap().to_vec()
        };
        let card = |domain: &Digest, epoch, first: u64, count| {
            let dealt = Dealt::new(4, domain, epoch, 1, &[1; 32], |_, _| ());
            let (tab, terms) = (dealt.table.tab, Terms { first, ..dealt.table.terms.clone() });
            let members = members(&dealt.setting, committee, voters.domain()).unwrap();
            [freshet::card::front(&tab, &terms), list(count, &statement(&members, &tab, &terms))].concat()
        };
        let apply =
            |board: &Board, kind, bytes: &[u8]| board.apply(committee, domain, 7, &[&[kind], bytes].concat());
        let (empty, good) = (Board::empty(), card(domain, 8, 1, 3));
        let carded = apply(&empty, CARD, &[&good[..], b"filler"].concat()).unwrap();
        assert!(served(&carded.next) == Some(8) && apply(&carded, CARD, &good).is_none());
        let mut forged = good.clone();
        *forged.last_mut().unwrap() ^= 1;
        for bad in [
            card(domain, 7, 1, 3),
            card(&[0; 48], 8, 1, 3),
            card(domain, 8, 2, 3),
            card(domain, 8, 1, 2),
            forged,
        ] {
            assert!(apply(&empty, CARD, &bad).is_none());
        }
        let running = Board { running: carded.next, ..Board::empty() };
        let calls = list(2, &retirement(running.running[..64].try_into().unwrap()));
        let retired = apply(&running, RETIREMENT, &calls).unwrap();
        assert!(retired.retired && apply(&retired, RETIREMENT, &calls).is_none());
        assert!(
            apply(&empty, RETIREMENT, &calls).is_none()
                && apply(&running, RETIREMENT, &calls[..100]).is_none()
        );
        assert!(apply(&running, RETIREMENT, &list(2, &retirement(&[0; 64]))).is_none());
        assert!(apply(&empty, NOTHING, &[]).is_some() && apply(&empty, 3, &[]).is_none());
        // A client reads f + 1 vouches, and nothing after them.
        let short = card(domain, 8, 1, 2);
        assert!(
            Keys::new(committee, domain, 8, &short).is_some()
                && Keys::new(committee, domain, 9, &short).is_none()
        );
        assert!(Keys::new(committee, domain, 8, &[&short[..], &[0]].concat()).is_none());
        assert!(Keys::new(committee, domain, 8, &card(domain, 8, 1, 1)).is_none());
    }
}
