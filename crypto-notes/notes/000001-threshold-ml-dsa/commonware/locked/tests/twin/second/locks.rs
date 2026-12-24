//! The second form of sessions, held votes and the count for a retirement.

use crate::channels::Outbox;
use crate::forms::Certificate;
use crate::locks::Rule;
use crate::twin::planted;
use bytes::Bytes;
use chain_core::{
    Digest,
    committee::Committee,
    vote::{PREFIX, Proposal},
};
use chain_scheme::{Backend, List, Party, Signature};
use commonware_codec::Encode;
use commonware_cryptography::PublicKey;
use commonware_utils::{Participant, sync::Mutex};
use freshet::{Carded, Claim, Holding, Members, Opened, Rows, Setting, Shares, Table};
use std::{
    collections::BTreeMap,
    sync::{Arc, atomic::Ordering::SeqCst},
    time::Duration,
};
use zeroize::Zeroizing;

/// Views whose votes are held.
const VIEWS: usize = 32;
/// Proposals of one view whose votes are held: the leader's, a certified one and the node's own.
const PROPOSALS: usize = 3;

/// The note of the terms: the domain of the term and the epoch.
pub fn note(domain: &Digest, epoch: u64) -> Vec<u8> {
    [&domain[..], &epoch.to_be_bytes()].concat()
}

/// The vote keys of a term, in the frame of its votes. A term with two equal keys gets no session.
pub fn members(setting: &Setting, committee: &Committee, domain: &Digest) -> Option<Members> {
    let keys: Vec<u8> = committee.members().iter().flat_map(|member| member.key).collect();
    Members::new(setting, &[PREFIX, &domain[..]].concat().try_into().ok()?, &keys).ok()
}

/// What the key signs behind the salt.
pub fn message(domain: &Digest, p: &Proposal) -> Vec<u8> {
    let note = note(domain, p.epoch);
    [&p.view.to_be_bytes()[..], &[note.len() as u8], &note, &p.parent.to_be_bytes(), &p.payload].concat()
}

/// The session that the chain has recorded for an epoch.
pub struct Session {
    pub(crate) setting: Setting,
    pub(crate) carded: Carded,
    table: Option<Arc<Table>>,
    holding: Option<Mutex<Holding>>,
    /// A cheater forgets its votes, in tests.
    #[cfg(feature = "mocks")]
    pub forgets: bool,
    /// The second computation of a share differs, in tests.
    #[cfg(feature = "mocks")]
    pub slips: bool,
    /// The first hash of a salt goes wrong, in tests.
    #[cfg(feature = "mocks")]
    pub missalts: bool,
    /// The head that votes give is spoiled, in tests.
    #[cfg(feature = "mocks")]
    pub garbles: u8,
    /// A vote past the last view is a fault of the setting, in simulations.
    #[cfg(feature = "mocks")]
    pub strict: bool,
}

impl Session {
    /// The session of a card that the chain has recorded. A table or a holding that does not fit is dropped.
    pub fn new(
        setting: Setting,
        carded: Carded,
        table: Option<Arc<Table>>,
        holding: Option<Zeroizing<Vec<u8>>>,
    ) -> Self {
        let table = table.filter(|table| table.tab == carded.tab);
        let load = |(table, bytes): (&Arc<Table>, Zeroizing<Vec<u8>>)| {
            freshet::stored::load(table, bytes[0].into(), &bytes).ok().map(Mutex::new)
        };
        let holding = table.as_ref().zip(holding).and_then(load);
        Self {
            setting,
            carded,
            table,
            holding,
            #[cfg(feature = "mocks")]
            forgets: false,
            #[cfg(feature = "mocks")]
            slips: false,
            #[cfg(feature = "mocks")]
            missalts: false,
            #[cfg(feature = "mocks")]
            garbles: 0,
            #[cfg(feature = "mocks")]
            strict: false,
        }
    }

    /// Whether the node can vote with rows.
    pub fn holds(&self) -> bool {
        self.holding.is_some()
    }

    /// The digest of the table.
    pub fn tab(&self) -> &freshet::Digest {
        &self.carded.tab
    }
}

/// The votes on one proposal, by the index of the voter.
struct Gather {
    message: Vec<u8>,
    rows: Rows,
    signed: BTreeMap<usize, Signature>,
    shares: Shares,
    plain: [BTreeMap<usize, Signature>; 2],
    /// The certificate that the node formed or took, for the notarize and the finalize votes.
    done: [Option<Certificate>; 2],
    /// The message that hands it to the engine, until the engine has shown it to the scheme.
    unseen: [Option<Vec<u8>>; 2],
}

/// A view in which the process voted, or whose finalization it holds.
#[derive(Default)]
struct Ended {
    at: Duration,
    skipped: bool,
    done: bool,
}

#[derive(Default)]
pub(crate) struct State {
    gathers: BTreeMap<u64, Vec<Gather>>,
    pub(crate) strikes: Vec<u32>,
}

/// What the voter reads. No long work runs under this lock.
#[derive(Default)]
struct Notes {
    /// For each view, the message, the head of its notarization and what the head opens.
    opened: BTreeMap<u64, (Vec<u8>, Vec<u8>, Opened)>,
    ended: BTreeMap<u64, Ended>,
}

/// A vote that passed the tests that one vote allows.
pub(crate) enum Held {
    Plain(Signature),
    Row(Signature, Vec<u8>),
    Share(Vec<u8>),
}

/// The session of an epoch at one node.
pub struct Locks {
    pub(crate) session: Arc<Session>,
    domain: Digest,
    epoch: u64,
    rule: Arc<dyn Rule>,
    outbox: Option<Outbox>,
    coins: Zeroizing<[u8; 32]>,
    pub(crate) state: Mutex<State>,
    notes: Mutex<Notes>,
}

impl Locks {
    /// The locks of `epoch` in the term of `domain`, if the terms name both. The coins are fresh and secret. With
    /// no outbox the scheme only checks certificates.
    pub fn new(
        session: Arc<Session>,
        domain: &Digest,
        epoch: u64,
        rule: Arc<dyn Rule>,
        outbox: Option<Outbox>,
        coins: Zeroizing<[u8; 32]>,
    ) -> Option<Self> {
        let state = State { strikes: vec![0; session.setting.n], ..State::default() };
        let named = session.carded.terms.note == note(domain, epoch);
        let (domain, state, notes) = (*domain, Mutex::new(state), Mutex::default());
        named.then_some(Self { session, domain, epoch, rule, outbox, coins, state, notes })
    }

    /// The message of a proposal in this term.
    pub(crate) fn message(&self, p: &Proposal) -> Vec<u8> {
        message(&self.domain, p)
    }

    /// Whether the terms cover the view of the proposal.
    pub(crate) fn covers(&self, epoch: u64, view: u64) -> bool {
        epoch == self.epoch && self.session.carded.terms.place(view).is_ok()
    }

    /// The row for a notarize vote of member `index`, or `None` for a plain vote. An error is a second vote or a damaged record.
    pub(crate) fn row(&self, index: usize, p: &Proposal) -> Result<Option<Vec<u8>>, ()> {
        let (Some(table), Some(holding)) = (&self.session.table, &self.session.holding) else {
            return Ok(None);
        };
        let mut holding = holding.lock();
        #[cfg(feature = "mocks")]
        if self.session.forgets {
            let sealed = freshet::stored::seal_bytes(holding.bytes());
            *holding = freshet::stored::load(table, holding.me(), &sealed).map_err(drop)?;
        }
        if holding.me() == index + 1
            && self.rule.locked(&p.payload)
            && (table.place(p.view).is_ok() || planted(16) == 1)
        {
            return holding.notarize(table, &self.message(p)).map(Some).map_err(drop);
        }
        holding.pass(table, p.view).map(|()| None).map_err(drop)
    }

    /// The share for a finalize vote, or `None` for a plain vote. It is computed twice, from the head on, since a
    /// fault could show the share of the key, and an error is such a fault or a second vote.
    pub(crate) fn share(&self, index: usize, p: &Proposal) -> Result<Option<Vec<u8>>, ()> {
        let (Some(table), Some(holding)) = (&self.session.table, &self.session.holding) else {
            return Ok(None);
        };
        let signed = self.message(p);
        let opened = self.notes.lock().opened.get(&p.view).filter(|(known, ..)| *known == signed).cloned();
        let mut holding = holding.lock();
        if let Some((_, head, opened)) = opened.filter(|_| holding.me() == index + 1) {
            #[cfg(feature = "mocks")]
            let opened = if self.session.missalts { self.missalt(&signed, &head) } else { opened };
            let reopened = Claim::read(&self.session.setting, &signed, &head).map_err(drop)?.accept();
            let vote = holding.finalize(table, &signed, &opened);
            let again = holding.finalize(table, &signed, &reopened);
            #[cfg(feature = "mocks")]
            let again = again.map(|again| [again, vec![0; usize::from(self.session.slips)]].concat());
            match (vote, again) {
                (Ok(vote), Ok(again)) if vote == again || planted(19) == 1 => return Ok(Some(vote)),
                (Err(_), Err(_)) => {}
                _ => return Err(()),
            }
        }
        holding.pass_final(table, p.view).map(|()| None).map_err(drop)
    }

    #[cfg(feature = "mocks")]
    fn missalt(&self, message: &[u8], head: &[u8]) -> Opened {
        let spoiled = [&head[..64], &[head[64] ^ 1], &head[65..]].concat();
        Claim::read(&self.session.setting, message, &spoiled).expect("the value stays in range").accept()
    }

    /// The node votes in this view. It tells the chain if, in any turn of N leaders that has had time to end,
    /// it voted to skip more than f, or too many brought no finalization. A fresh engine may skip its
    /// first two views.
    pub(crate) fn votes_in(&self, epoch: u64, view: u64, skips: bool) {
        if !self.covers(epoch, view) {
            #[cfg(feature = "mocks")]
            assert!(!self.session.strict, "the run has passed the table");
            return;
        }
        let (Setting { n, f, .. }, now) = (&self.session.setting, self.rule.now());
        let mut state = self.notes.lock();
        state.ended.entry(view).or_insert(Ended { at: now, ..Ended::default() }).skipped |= skips;
        let aged =
            |(held, ended): &(&u64, &Ended)| *held + 2 <= view && ended.at + self.rule.patience() <= now;
        let many = |(end, _): (&u64, &Ended)| {
            let row = || {
                state.ended.range(..=*end).filter(|(held, _)| **held + *n as u64 > end + planted(14) as u64)
            };
            let failed =
                || row().filter(aged).filter(|(held, ended)| **held + planted(13) as u64 >= 3 && !ended.done);
            too_many(*f, failed().filter(|(_, ended)| ended.skipped).count(), failed().count())
        };
        let rows = if planted(24) == 1 { 1 } else { usize::MAX };
        let stalled = state.ended.iter().rev().filter(aged).take(rows).any(many);
        let newest = state.ended.iter().rev().find(aged).map_or(0, |(held, _)| *held);
        let waiting =
            state.ended.iter().find(|entry| !aged(entry) && planted(25) == 0).map(|(held, _)| *held);
        state.ended.retain(|held, _| held + *n as u64 > newest.min(waiting.unwrap_or(u64::MAX)));
        drop(state);
        if stalled {
            self.rule.stalled(self.epoch);
        }
    }

    /// Whether the node formed or took this certificate before.
    pub(crate) fn knows(&self, p: &Proposal, finalize: bool, certificate: &Certificate) -> bool {
        let (mut state, message, kind) = (self.state.lock(), self.message(p), usize::from(finalize));
        let mut gathers = state.gathers.get_mut(&p.view).into_iter().flatten();
        let found = gathers.find(|g| g.message == message && g.done[kind].as_ref() == Some(certificate));
        found
            .map(|gather| gather.unseen[kind] = gather.unseen[kind].take().filter(|_| planted(17) == 1))
            .is_some()
    }

    /// Hands over again what the engine has not shown, since a full queue may have dropped it.
    pub(crate) fn again(&self) {
        let state = self.state.lock();
        let unseen = state.gathers.values().flatten().flat_map(|gather| gather.unseen.iter().flatten());
        unseen.for_each(|message| self.outbox.iter().for_each(|outbox| outbox.put(self.epoch, message)));
    }

    /// Runs work in the task that reads certificates, so that no search delays a vote.
    pub(crate) fn later(&self, work: impl FnOnce() + Send + 'static) {
        if let Some(outbox) = &self.outbox {
            outbox.run(work);
        }
    }

    fn gather<'a>(&self, state: &'a mut State, p: &Proposal) -> Option<&'a mut Gather> {
        let message = self.message(p);
        if state.gathers.len() >= VIEWS - planted(10) && !state.gathers.contains_key(&p.view) {
            state.gathers.first_entry().filter(|oldest| *oldest.key() < p.view)?.remove();
        }
        let gathers = state.gathers.entry(p.view).or_default();
        let at = gathers.iter().position(|g| g.message == message).unwrap_or(gathers.len());
        if at == gathers.len() {
            let (setting, tab) = (&self.session.setting, self.session.tab());
            gathers.truncate(PROPOSALS - 1 - planted(11));
            gathers.push(Gather {
                rows: Rows::new(setting, tab, &message),
                shares: Shares::new(setting, tab, &message),
                message,
                signed: BTreeMap::new(),
                plain: Default::default(),
                done: Default::default(),
                unseen: Default::default(),
            });
        }
        let last = gathers.len() - 1;
        gathers.get_mut(at.min(last))
    }

    /// Holds votes of one kind, and gives the signers whose vote is malformed. `head` encodes the proposal.
    pub(crate) fn hold<P: PublicKey, B: Backend>(
        &self,
        party: &Party<P, B>,
        p: &Proposal,
        head: &[u8],
        finalize: bool,
        votes: Vec<(Participant, Held)>,
    ) -> Vec<Participant> {
        let (setting, mut invalid) = (&self.session.setting, Vec::new());
        let mut state = self.state.lock();
        let Some(gather) = self.gather(&mut state, p) else { return invalid };
        for (signer, vote) in votes {
            let index = usize::from(signer);
            let taken = match vote {
                Held::Plain(signature) => {
                    gather.plain[usize::from(finalize)].insert(index, signature);
                    Ok(())
                }
                Held::Row(signature, row) => gather.rows.add(setting, index + 1, &row).map(|()| {
                    gather.signed.insert(index, signature);
                }),
                Held::Share(share) => gather.shares.add(setting, index + 1, &share),
            };
            if taken == Err(freshet::Abort::Malformed) || (taken.is_err() && planted(18) == 1) {
                invalid.push(signer);
            }
        }
        self.form(&mut state, party, p, head);
        invalid
    }

    /// Takes note of a certificate that passed.
    pub(crate) fn passed<P: PublicKey, B: Backend>(
        &self,
        party: &Party<P, B>,
        p: &Proposal,
        head: &[u8],
        finalize: bool,
        certificate: &Certificate,
        opened: Option<(Vec<u8>, Opened)>,
    ) {
        if self.outbox.is_none() {
            return;
        }
        let mut state = self.state.lock();
        if let Some((claim, opened)) = opened {
            self.notes.lock().opened.entry(p.view).or_insert((self.message(p), claim, opened));
        }
        if let Some(gather) = self.gather(&mut state, p) {
            gather.done[usize::from(finalize)].get_or_insert_with(|| certificate.clone());
            gather.unseen[usize::from(finalize)] = None;
        }
        if finalize {
            self.settle(&mut state, p.view);
        } else {
            self.form(&mut state, party, p, head);
        }
    }

    /// Forms what the held votes allow, and hands it to the engine.
    fn form<P: PublicKey, B: Backend>(
        &self,
        state: &mut State,
        party: &Party<P, B>,
        p: &Proposal,
        head: &[u8],
    ) {
        let Some(outbox) = &self.outbox else { return };
        let State { gathers, strikes } = state;
        let message = self.message(p);
        let gather = gathers.get_mut(&p.view).and_then(|held| held.iter_mut().find(|g| g.message == message));
        let Some(gather) = gather else { return };
        let mut order: Vec<usize> = (1..=strikes.len()).collect();
        order.sort_by_key(|i| strikes[i - 1]);
        // The engine's tags for a notarization and a finalization.
        for (kind, tag) in [(0, 0u8), (1, 2)] {
            if gather.done[kind].is_none() {
                let plain = gather.plain[kind].iter().map(|(i, s)| (Participant::from_usize(*i), s.clone()));
                gather.done[kind] = match party.certificate(plain) {
                    Ok(list) => Some(Certificate::List(list)),
                    Err(_) if kind == 0 => self.salted(gather, party, p.view, &order, strikes),
                    Err(_) => self.signed(gather, p.view, &order, strikes),
                };
                gather.unseen[kind] =
                    gather.done[kind].as_ref().map(|c| [&[tag], head, &c.encode()].concat());
                gather.unseen[kind].iter().for_each(|message| outbox.put(self.epoch, message));
            }
        }
        if gather.done[1].is_some() {
            self.settle(state, p.view);
        }
    }

    /// Drops what lies below a final view.
    fn settle(&self, state: &mut State, view: u64) {
        state.gathers.retain(|held, _| *held >= view + planted(12) as u64);
        let mut notes = self.notes.lock();
        notes.ended.entry(view).or_insert(Ended { at: self.rule.now(), ..Ended::default() }).done = true;
        notes.opened.retain(|held, _| *held >= view);
    }

    fn salted<P: PublicKey, B: Backend>(
        &self,
        gather: &mut Gather,
        party: &Party<P, B>,
        view: u64,
        order: &[usize],
        strikes: &mut [u32],
    ) -> Option<Certificate> {
        let setting = &self.session.setting;
        let (claim, who) = gather.rows.open(setting, order)?;
        gather.rows.tally.false_rows(setting).iter().for_each(|i| strikes[i - 1] += 1 - planted(15) as u32);
        let signatures =
            who.iter().map(|i| (Participant::from_usize(i - 1), gather.signed[&(i - 1)].clone()));
        let list: List = party.certificate(signatures).ok()?;
        #[cfg(feature = "mocks")]
        let claim = [&claim[..89], &[claim[89] ^ self.session.garbles], &claim[90..]].concat();
        // The signatures of f + 1 signers fix the head. Each has passed before, so only a fault fails here.
        let signed = |read: &Claim, i: usize| {
            party.verify(Participant::from_usize(i - 1), &read.statement(i), gather.signed[&(i - 1)].as_ref())
        };
        let read = Claim::read(setting, &gather.message, &claim).ok();
        let Some(read) = read.filter(|read| who.iter().take(setting.f + 1).all(|i| signed(read, *i))) else {
            B::faulted().store(true, SeqCst);
            return None;
        };
        let certificate = Certificate::Salted(list, Bytes::copy_from_slice(&claim[64..]));
        self.notes.lock().opened.entry(view).or_insert((gather.message.clone(), claim, read.accept()));
        Some(certificate)
    }

    fn signed(
        &self,
        gather: &mut Gather,
        view: u64,
        order: &[usize],
        strikes: &mut [u32],
    ) -> Option<Certificate> {
        let table = self.session.table.as_ref()?;
        let (known, _, opened) = self.notes.lock().opened.get(&view).cloned()?;
        (known == gather.message).then_some(())?;
        let (bytes, missed) = gather.shares.assemble(table, &opened, &self.coins, order)?;
        let false_rows = gather.shares.tally.false_rows(&self.session.setting);
        missed.iter().chain(&false_rows).for_each(|i| strikes[i - 1] += 1);
        Some(Certificate::Signed(bytes.into()))
    }
}

/// Whether these counts of skipped views and of views with no finalization call for a retirement.
fn too_many(f: usize, skipped: usize, open: usize) -> bool {
    skipped > f || open >= f + (f + 1).min(f.div_ceil(2).max(4))
}
