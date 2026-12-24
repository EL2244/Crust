//! The second form of the records, without the locks, the disk and the actor's queue.

use super::locks::{members, note};
use crate::twin::planted;
use bytes::Bytes;
use chain_core::{
    DIGEST, Digest,
    committee::{Committee, faults, quorum},
    header::{Header, epoch, is_last},
    list,
};
use freshet::{Carded, Setting, Terms, card::statement, members::retirement};
use std::collections::{BTreeMap, HashMap};

const NOTHING: u8 = 0;
const CARD: u8 = 1;
const RETIREMENT: u8 = 2;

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
    let body = statement(&members(&setting, committee, domain)?, card[..64].try_into().ok()?, &terms);
    let first = terms.first == 1 || planted(40) == 1;
    let named = terms.note == note(domain, epoch) && first && count > setting.f;
    (named && list::check(committee, domain, &body, count, card.get(at..end)?)).then_some((at, end))
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Board {
    pub running: Bytes,
    pub retired: bool,
    pub next: Bytes,
}

pub type Stored = (u64, Board, Board);

impl Board {
    pub fn apply(&self, committee: &Committee, domain: &Digest, at: u64, payload: &[u8]) -> Option<Board> {
        let (mut board, n) = (self.clone(), committee.size());
        match payload.split_first()? {
            (&NOTHING, _) => {}
            (&CARD, card) if self.next.is_empty() || planted(41) == 1 => {
                let (head, _) = vouched(committee, domain, at + 1, quorum(n), card)?;
                board.next = Bytes::copy_from_slice(&card[..head]);
            }
            (&RETIREMENT, calls) if !self.running.is_empty() && !self.retired => {
                let (count, body) = (faults(n) + 1, retirement(self.running[..64].try_into().ok()?));
                let calls = calls.get(..list::size(n, count))?;
                board.retired = list::check(committee, domain, &body, count, calls);
                board.retired.then_some(())?;
            }
            _ => return None,
        }
        Some(board)
    }
}

pub struct After {
    height: u64,
    pub board: Board,
    locked: bool,
}

pub struct Inner {
    pub blocks: HashMap<Digest, After>,
    committee: Option<Committee>,
    pub cards: BTreeMap<u64, Bytes>,
    pub stored: (u64, Board),
    asked: Option<u64>,
}

#[derive(Debug, PartialEq)]
pub enum Request {
    Recorded(u64, [u8; 64]),
    Retired(u64),
    Erase(u64),
    Write(u64, Board, Board),
}

pub fn served(card: &[u8]) -> Option<u64> {
    Some(u64::from_be_bytes(card.get(65 + DIGEST..73 + DIGEST)?.try_into().ok()?))
}

pub fn session(n: usize, domain: &Digest, epoch: u64, card: &[u8]) -> Option<(Setting, Carded)> {
    let setting = Setting::new(n).ok()?;
    let (carded, _) = Carded::read(&setting, card).ok()?;
    (carded.terms.note == note(domain, epoch + planted(42) as u64)).then_some(())?;
    Some((setting, carded))
}

pub fn below(at: u64, signs: bool, served: bool) -> u64 {
    if signs || planted(43) == 1 { at + u64::from(!served) } else { u64::MAX }
}

impl Inner {
    pub fn start(found: &Option<Stored>) -> Self {
        let mut cards = BTreeMap::new();
        for Board { running, next, .. } in found.iter().flat_map(|(_, before, after)| [before, after]) {
            cards.extend([running, next].into_iter().filter_map(|card| Some((served(card)?, card.clone()))));
        }
        Inner { blocks: HashMap::new(), committee: None, cards, stored: Default::default(), asked: None }
    }

    pub fn locked(&self, payload: &[u8]) -> bool {
        Digest::try_from(payload)
            .is_ok_and(|digest| self.blocks.get(&digest).is_some_and(|after| after.locked))
    }

    pub fn stalled(&mut self, epoch: u64) -> bool {
        (!self.stored.1.retired || planted(44) == 1) && self.asked.replace(epoch) != Some(epoch)
    }

    pub fn build(
        &self,
        length: u64,
        parent: &Header,
        retirements: &BTreeMap<u64, Bytes>,
        cards: &BTreeMap<u64, Bytes>,
    ) -> Option<Vec<u8>> {
        let height = parent.height + 1;
        let (board, at) = (&self.blocks.get(&parent.digest())?.board, epoch(length, height));
        let domain = if parent.is_turn() { parent.digest() } else { parent.domain };
        let offers = [(RETIREMENT, retirements.get(&at)), (CARD, cards.get(&(at + 1)))];
        let offers = offers.into_iter().filter_map(|(kind, bytes)| Some([&[kind], &bytes?[..]].concat()));
        let fits = |record: &Vec<u8>| {
            let committee = self.committee.as_ref().filter(|_| !is_last(length, height) || planted(45) == 1);
            committee.is_some_and(|committee| board.apply(committee, &domain, at, record).is_some())
        };
        offers.chain([vec![NOTHING]]).find(|record| record.len() == 1 || fits(record))
    }

    pub fn step(&mut self, length: u64, header: &Header, payload: &[u8], committee: &Committee) -> bool {
        if self.blocks.contains_key(&header.digest()) {
            return true;
        }
        let parent = self.blocks.get(&header.parent).map(|parent| parent.board.clone());
        let (last, at) = (is_last(length, header.height), epoch(length, header.height));
        let board = parent.and_then(|parent| match last {
            true if payload.first() != Some(&NOTHING) => None,
            true if header.is_turn() && planted(46) == 0 => Some(Board::default()),
            true => Some(Board { running: parent.next, ..Board::default() }),
            false => parent.apply(committee, &header.domain, at, payload),
        });
        let Some(board) = board else { return false };
        let locked = (!last || planted(47) == 1) && !board.running.is_empty() && !board.retired;
        self.blocks.insert(header.digest(), After { height: header.height, board, locked });
        true
    }

    pub fn finalized(&mut self, length: u64, header: &Header, committee: &Committee) -> Vec<Request> {
        let (height, mut sent) = (header.height, Vec::new());
        let at = epoch(length, height + 1);
        let board = self.blocks[&header.digest()].board.clone();
        self.blocks.retain(|digest, after| after.height > height || *digest == header.digest());
        self.committee = Some(committee.clone());
        if board.running.is_empty() {
            self.cards.remove(&at);
        } else {
            self.cards.insert(at, board.running.clone());
        }
        self.cards.retain(|held, _| held + 2 - planted(48) as u64 >= at);
        if let Some(tab) = board.next.first_chunk().filter(|_| self.stored.1.next.is_empty()) {
            sent.push(Request::Recorded(at + 1, *tab));
        }
        if board.retired && !self.stored.1.retired {
            sent.push(Request::Retired(at));
        }
        if header.is_turn() {
            sent.push(Request::Erase(at + 1));
        }
        let before = std::mem::replace(&mut self.stored.1, board.clone());
        if height <= self.stored.0 || (before == board && (!is_last(length, height) || planted(49) == 1)) {
            return sent;
        }
        self.stored.0 = height;
        sent.push(Request::Write(height, before, board));
        sent
    }

    pub fn resume(
        &mut self,
        length: u64,
        tip: &Header,
        found: Option<Stored>,
        committee: Committee,
    ) -> Vec<Request> {
        let (height, digest, mut sent) = (tip.height, tip.digest(), Vec::new());
        let running = epoch(length, height + 1);
        let fits = |(at, ..): &Stored| at + 1 >= running * length && *at <= height + 1 - planted(50) as u64;
        let found = found.filter(fits);
        let coming = running + 1;
        if found.is_none() {
            self.cards.clear();
            sent.push(Request::Write(height, Board::default(), Board::default()));
        }
        let (at, before, after) = found.unwrap_or((height, Default::default(), Default::default()));
        let board = if at > height { before } else { after };
        if let Some(tab) = board.next.first_chunk() {
            sent.push(Request::Recorded(coming, *tab));
        }
        self.cards.retain(|held, _| *held + 1 < coming + planted(51) as u64);
        if !board.running.is_empty() {
            self.cards.insert(coming - 1, board.running.clone());
        }
        (self.stored, self.committee) = ((at, board.clone()), Some(committee));
        self.blocks.insert(digest, After { height, board, locked: false });
        sent
    }
}
