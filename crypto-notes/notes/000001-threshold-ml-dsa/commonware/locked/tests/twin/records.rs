use super::alt::records::{self as alt, Inner, Request};
use super::{Draw, Outcome, Signers, compare, same};
use crate::locks::{members, note};
use crate::record::*;
use bytes::Bytes;
use chain_core::{
    Digest, NONE,
    committee::Committee,
    header::{Header, domain_after, epoch, is_last},
};
use freshet::{PK_LEN, Setting, Terms, card, members::retirement};
use std::collections::BTreeMap;

fn plain(board: &Board) -> alt::Board {
    alt::Board { running: board.running.clone(), retired: board.retired, next: board.next.clone() }
}

fn present(stored: &Option<alt::Stored>) -> Option<Stored> {
    let board =
        |b: &alt::Board| Board { running: b.running.clone(), retired: b.retired, next: b.next.clone() };
    stored.as_ref().map(|(at, before, after)| (*at, board(before), board(after)))
}

/// A card on drawn keys, with the vouches of these members.
pub fn card(
    signers: &Signers,
    draw: &mut Draw,
    domain: &Digest,
    epoch: u64,
    first: u64,
    who: &[usize],
) -> Vec<u8> {
    let setting = Setting::new(signers.committee.size()).unwrap();
    let terms = Terms { note: note(domain, epoch), first, views: 2, span: 2, keys: draw.bytes(PK_LEN) };
    let (tab, members) = (draw.array(), members(&setting, &signers.committee, domain).unwrap());
    [card::front(&tab, &terms), signers.list(domain, who, &card::statement(&members, &tab, &terms))].concat()
}

fn cards(signers: &Signers) -> Outcome {
    let (mut draw, domain, committee) = (Draw(7), [2; 48], &signers.committee);
    for _ in 0..60 {
        let (who, first) =
            (draw.pick(&[&[1][..], &[0, 3], &[0, 1, 2], &[0, 1, 2, 3]]), draw.pick(&[1, 1, 2]));
        let good = card(signers, &mut draw, &domain, 5, first, who);
        for bytes in [draw.spoil(&good), draw.spoil(&good[..140]), good] {
            let (epoch, count) = (draw.pick(&[5, 5, 5, 6]), draw.pick(&[who.len(), who.len(), 0, 2, 4]));
            let found = vouched(committee, &domain, epoch, count, &bytes);
            same("vouched", alt::vouched(committee, &domain, epoch, count, &bytes), found)?;
            same("served", alt::served(&bytes), served(&bytes))?;
            let shown = |(setting, c): (Setting, freshet::Carded)| (setting.n, c.tab, c.terms.encode());
            let n = draw.pick(&[3, 4, 4, 4, 129]);
            let session = recorded(n, &domain, epoch, &bytes).map(shown);
            same("session", alt::session(n, &domain, epoch, &bytes).map(shown), session)?;
        }
    }
    for (at, signs, served) in [0, 9].into_iter().flat_map(|at| (0..4).map(move |k| (at, k < 2, k % 2 == 0)))
    {
        same("below", alt::below(at, signs, served), below(at, signs, served))?;
    }
    Ok(())
}

/// The calls of the service on the crate's form, with its requests in the order in which it sends them.
fn step(records: &mut Records, length: u64, header: &Header, payload: &[u8], committee: &Committee) -> bool {
    if records.tested(&header.digest()) {
        return true;
    }
    let after = records.board(&header.parent).and_then(|b| b.after(length, committee, header, payload));
    after.map(|(board, locked)| records.note(&header.digest(), header.height, board, locked)).is_some()
}

fn finalized(records: &mut Records, length: u64, header: &Header, committee: &Committee) -> Vec<Request> {
    let at = epoch(length, header.height + 1);
    let settled = records.finalized(length, header, &header.digest(), committee);
    let write = settled.write.map(|(a, b)| Request::Write(header.height, plain(&a), plain(&b)));
    let recorded = settled.recorded.map(|tab| Request::Recorded(at + 1, tab));
    let (retired, turn) = (Request::Retired(at), Request::Erase(at + 1));
    let sent = [recorded, settled.retired.then_some(retired), settled.turn.then_some(turn), write];
    sent.into_iter().flatten().collect()
}

fn resume(r: &mut Records, length: u64, tip: &Header, disk: Option<Stored>, k: &Committee) -> Vec<Request> {
    let (height, mut sent) = (tip.height, Vec::new());
    let (running, stored) = (epoch(length, height + 1), disk.filter(|stored| fits(length, height, stored.0)));
    if stored.is_none() {
        r.forget();
        sent.push(Request::Write(height, alt::Board::default(), alt::Board::default()));
    }
    let found = found(height, stored);
    sent.extend(tab_of(&found.1.next).map(|tab| Request::Recorded(running + 1, tab)));
    r.resume(&tip.digest(), height, running, found, k.clone());
    sent
}

struct Chain<'a> {
    signers: &'a Signers,
    draw: Draw,
    length: u64,
    alt: Inner,
    lib: Records,
    disk: Option<alt::Stored>,
    /// The final headers, and all that were proposed.
    finals: Vec<Header>,
    seen: Vec<Header>,
    made: BTreeMap<(Digest, u64), Vec<u8>>,
}

impl Chain<'_> {
    fn write(&mut self, sent: &[Request]) {
        for request in sent {
            if let Request::Write(at, before, after) = request {
                self.disk = Some((*at, before.clone(), after.clone()));
            }
        }
    }

    fn good_card(&mut self, domain: &Digest, epoch: u64) -> Vec<u8> {
        if self.draw.one_in(4) || !self.made.contains_key(&(*domain, epoch)) {
            let made = card(self.signers, &mut self.draw, domain, epoch, 1, &[0, 2, 3]);
            self.made.insert((*domain, epoch), made);
        }
        self.made[&(*domain, epoch)].clone()
    }

    fn propose(&mut self) -> Outcome {
        let tip = self.finals.last().unwrap().clone();
        let above: Vec<_> = self.seen.iter().filter(|h| h.height > tip.height).cloned().collect();
        let parent = if above.is_empty() || self.draw.one_in(2) { tip } else { self.draw.pick(&above) };
        let (height, mut domain) = (parent.height + 1, domain_after(&parent));
        let at = epoch(self.length, height);
        let running =
            self.alt.blocks.get(&parent.digest()).and_then(|after| after.board.running.first_chunk());
        let tab = running.copied().filter(|_| !self.draw.one_in(8)).unwrap_or([0; 64]);
        let who = self.draw.pick(&[&[1, 2][..], &[0, 3], &[0, 3], &[2]]);
        let (card, calls) =
            (self.good_card(&domain, at + 1), self.signers.list(&domain, who, &retirement(&tab)));
        let draw = &mut self.draw;
        let mut offer = |good: &[u8], epoch: u64| match draw.below(8) {
            0 => BTreeMap::new(),
            1 => BTreeMap::from([(epoch, Bytes::from(draw.spoil(good)))]),
            2 => BTreeMap::from([(epoch + 1, Bytes::copy_from_slice(good))]),
            3 if draw.one_in(6) => BTreeMap::from([(epoch, Bytes::new())]),
            _ => BTreeMap::from([(epoch, Bytes::copy_from_slice(good))]),
        };
        let (mut retirements, cards) = (offer(&calls, at), offer(&card, at + 1));
        retirements.retain(|_, _| draw.one_in(3));
        let built = self.lib.build(self.length, &parent, &retirements, &cards);
        same("build", self.alt.build(self.length, &parent, &retirements, &cards), built.clone())?;
        let payload = match draw.below(12) {
            0 => [&[1], &card[..], b"more"].concat(),
            1 => [&[2], &calls[..], b"more"].concat(),
            2 => draw.spoil(&[&[1], &card[..]].concat()),
            3 => draw.spoil(&[&[2], &calls[..]].concat()),
            4 => draw.pick(&[&[][..], &[3], &[1], &[2]]).to_vec(),
            5 | 6 => vec![0, 9],
            _ => built.unwrap_or_default(),
        };
        let turn = draw.one_in(if is_last(self.length, height) { 4 } else { 40 });
        domain[0] ^= u8::from(draw.one_in(30));
        let next = if turn { self.signers.committee.digest() } else { NONE };
        let header = Header { height, parent: parent.digest(), domain, next, body: draw.array() };
        for _ in 0..1 + usize::from(draw.one_in(8)) {
            let passed = step(&mut self.lib, self.length, &header, &payload, &self.signers.committee);
            same("step", self.alt.step(self.length, &header, &payload, &self.signers.committee), passed)?;
        }
        self.seen.push(header);
        Ok(())
    }

    fn finalize(&mut self) -> Outcome {
        let tip = self.finals.last().unwrap().clone();
        let tested = |h: &&Header| h.parent == tip.digest() && self.alt.blocks.contains_key(&h.digest());
        let header = self.seen.iter().rev().find(tested).cloned().unwrap_or(tip.clone());
        let sent = self.alt.finalized(self.length, &header, &self.signers.committee);
        same("finalized", &sent, &finalized(&mut self.lib, self.length, &header, &self.signers.committee))?;
        self.write(&sent);
        self.finals.extend((header.height > tip.height).then_some(header));
        Ok(())
    }

    /// The store of the chain may lie one block behind the board, and the board may be lost or stale.
    fn restart(&mut self) -> Outcome {
        if self.finals.len() > 1 && self.draw.one_in(2) {
            self.finals.pop();
        }
        match self.draw.below(12) {
            0 => self.disk = None,
            1 => self.disk.iter_mut().for_each(|disk| disk.0 = disk.0.saturating_sub(self.length)),
            2 => self.disk.iter_mut().for_each(|disk| disk.0 += 2),
            _ => {}
        }
        let (tip, committee) = (self.finals.last().unwrap().clone(), &self.signers.committee);
        (self.alt, self.lib) = (Inner::start(&self.disk), Records::new(&present(&self.disk)));
        self.look()?;
        let sent = self.alt.resume(self.length, &tip, self.disk.clone(), committee.clone());
        same("resume", &sent, &resume(&mut self.lib, self.length, &tip, present(&self.disk), committee))?;
        self.write(&sent);
        Ok(())
    }

    fn look(&self) -> Outcome {
        for digest in self.seen.iter().rev().take(12).map(Header::digest) {
            let board = self.alt.blocks.get(&digest).map(|after| after.board.clone());
            same("tested", board.is_some(), self.lib.tested(&digest))?;
            same("board", board, self.lib.board(&digest).as_ref().map(plain))?;
            for payload in [&digest[..], &digest[..47], &[&digest[..], &[0]].concat()] {
                same("locked", self.alt.locked(payload), self.lib.locked(payload))?;
            }
        }
        let at = epoch(self.length, self.finals.last().unwrap().height);
        for epoch in at.saturating_sub(4)..at + 4 {
            same("card", self.alt.cards.get(&epoch).cloned(), self.lib.card(epoch))?;
        }
        same("open", self.alt.stored.1.next.is_empty(), self.lib.open())
    }
}

fn chains(signers: &Signers) -> Outcome {
    let (mut locked, mut retired) = (0, 0);
    for (seed, length) in [(8, 2), (9, 3), (10, 4), (11, 5)] {
        let next = signers.committee.digest();
        let genesis = Header { height: length - 1, parent: NONE, domain: NONE, next, body: NONE };
        let (alt, lib, finals) = (Inner::start(&None), Records::new(&None), vec![genesis.clone()]);
        let (draw, disk, made) = (Draw(seed), None, BTreeMap::new());
        let mut chain = Chain { signers, draw, length, alt, lib, disk, finals, seen: vec![genesis], made };
        chain.restart()?;
        for _ in 0..250 {
            match chain.draw.below(16) {
                0..8 => chain.propose()?,
                8..13 => chain.finalize()?,
                13 | 14 => {
                    let epoch =
                        epoch(length, chain.finals.last().unwrap().height) + chain.draw.below(2) as u64;
                    same("stalled", chain.alt.stalled(epoch), chain.lib.stalled(epoch))?;
                }
                _ => chain.restart()?,
            }
            chain.look()?;
            locked += usize::from(chain.lib.locked(&chain.seen.last().unwrap().digest()));
            retired += usize::from(chain.alt.stored.1.retired);
        }
    }
    assert!(locked > 20 && retired > 20, "{locked}, {retired}");
    Ok(())
}

#[test]
fn cards_and_chains() {
    let signers = Signers::new(4);
    compare(&[40, 42, 43], || cards(&signers));
    compare(&[41, 44, 45, 46, 47, 48, 49, 50, 51], || chains(&signers));
}
