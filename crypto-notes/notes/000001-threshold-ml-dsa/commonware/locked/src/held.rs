//! The votes that a node holds until they give a certificate.

use crate::ext::{Host, Keys};
use crate::forms::Certificate;
use crate::maps::{keep, keys};
use crate::notes::Known;
use crate::session::{Session, message, note};
use bytes::Bytes;
use chain_core::{Digest, vote::Proposal};
use chain_scheme::Signature;
use freshet::{Abort, Claim, Opened, Rows, Setting, Shares};
use std::{collections::BTreeMap, sync::Arc};
use zeroize::Zeroizing;

/// Views whose votes are held.
const VIEWS: usize = 32;
/// Proposals of one view whose votes are held: the leader's, a certified one and the node's own.
const PROPOSALS: usize = 3;

/// A vote that passed the tests that one vote allows.
pub(crate) enum Held {
    Plain(Signature),
    Row(Signature, Vec<u8>),
    Share(Vec<u8>),
}

/// What is held for the notarize votes, or for the finalize votes.
struct Kind {
    plain: Vec<Option<Signature>>,
    /// The certificate that the node formed or took.
    done: Option<Certificate>,
    /// The message that hands it to the engine, until the engine has shown it to the scheme.
    unseen: Option<Vec<u8>>,
}

/// The votes on one proposal, by the index of the voter.
struct Gather {
    message: Vec<u8>,
    rows: Rows,
    signed: Vec<Option<Signature>>,
    shares: Shares,
    /// For the notarize and the finalize votes.
    kinds: Vec<Kind>,
}

fn empty(n: usize) -> Vec<Option<Signature>> {
    let mut out = Vec::new();
    for _ in 0..n {
        out.push(None);
    }
    out
}

impl Gather {
    #[allow(clippy::vec_init_then_push)]
    fn new(session: &Session, message: &[u8]) -> Self {
        let (setting, tab) = (&session.setting, session.tab());
        let mut kinds = Vec::new();
        kinds.push(Kind { plain: empty(setting.n), done: None, unseen: None });
        kinds.push(Kind { plain: empty(setting.n), done: None, unseen: None });
        Gather {
            message: message.to_vec(),
            rows: Rows::new(setting, tab, message),
            signed: empty(setting.n),
            shares: Shares::new(setting, tab, message),
            kinds,
        }
    }

    /// Takes the vote of a member, and tells whether it is malformed.
    fn add(&mut self, setting: &Setting, kind: usize, index: usize, vote: &Held) -> bool {
        match vote {
            Held::Plain(signature) => {
                self.kinds[kind].plain[index] = Some(signature.clone());
                false
            }
            Held::Row(signature, row) => {
                let taken = self.rows.add(setting, index + 1, row);
                if taken.is_ok() {
                    self.signed[index] = Some(signature.clone());
                }
                malformed(taken)
            }
            Held::Share(share) => malformed(self.shares.add(setting, index + 1, share)),
        }
    }

    /// The signatures of these parties alone.
    fn chosen(&self, who: &[usize]) -> Vec<Option<Signature>> {
        let mut out = empty(self.signed.len());
        for j in 0..who.len() {
            out[who[j] - 1] = self.signed[who[j] - 1].clone();
        }
        out
    }

    fn signs<K: Keys>(&self, keys: &K, read: &Claim, i: usize) -> bool {
        match &self.signed[i - 1] {
            Some(signature) => keys.verify(i - 1, &read.statement(i), signature.as_ref()),
            None => false,
        }
    }

    /// What the head opens, if the first f + 1 of these parties signed for it. Their signatures fix the head.
    fn fixed<K: Keys>(&self, keys: &K, setting: &Setting, head: &[u8], who: &[usize]) -> Option<Opened> {
        let read = Claim::read(setting, &self.message, head).ok()?;
        let mut good = true;
        let mut j = 0;
        while good && j < who.len() && j < setting.f + 1 {
            good = self.signs(keys, &read, who[j]);
            j += 1;
        }
        if good { Some(read.accept()) } else { None }
    }
}

fn malformed(taken: Result<(), Abort>) -> bool {
    matches!(taken, Err(Abort::Malformed))
}

/// The place of the gather on this message, or the length.
fn place(held: &[Gather], message: &[u8]) -> usize {
    let mut at = 0;
    while at < held.len() && held[at].message[..] != *message {
        at += 1;
    }
    at
}

/// Strikes and index of each member in one number.
fn ranks(strikes: &[u32]) -> Vec<u64> {
    let mut out = Vec::new();
    for i in 0..strikes.len() {
        out.push(256 * strikes[i] as u64 + i as u64);
    }
    out
}

/// The parties from 1 on, those with fewer strikes first.
pub(crate) fn order(strikes: &[u32]) -> Vec<usize> {
    let mut ranked = ranks(strikes);
    ranked.sort_unstable();
    let mut out = Vec::new();
    for k in 0..ranked.len() {
        out.push((ranked[k] % 256) as usize + 1);
    }
    out
}

fn strike(strikes: &mut [u32], parties: &[usize]) {
    for k in 0..parties.len() {
        strikes[parties[k] - 1] = strikes[parties[k] - 1].saturating_add(1);
    }
}

fn is(done: &Option<Certificate>, certificate: &Certificate) -> bool {
    match done {
        Some(done) => done == certificate,
        None => false,
    }
}

fn put<H: Host>(host: &mut H, message: &Option<Vec<u8>>) {
    if let Some(message) = message {
        host.put(message);
    }
}

fn put_all<H: Host>(host: &mut H, held: &[Gather]) {
    for at in 0..held.len() {
        put(host, &held[at].kinds[0].unseen);
        put(host, &held[at].kinds[1].unseen);
    }
}

/// The message for the engine: its tag (0 for a notarization, 2 for a finalization), the proposal and the certificate.
fn handed(kind: usize, head: &[u8], done: &Option<Certificate>) -> Option<Vec<u8>> {
    let certificate = done.as_ref()?.bytes();
    let mut out = Vec::new();
    out.push(2 * kind as u8);
    out.extend_from_slice(head);
    out.extend_from_slice(&certificate);
    Some(out)
}

/// The held votes by view, and the strikes against each member.
pub(crate) struct State {
    gathers: BTreeMap<u64, Vec<Gather>>,
    pub(crate) strikes: Vec<u32>,
}

impl State {
    pub fn new(n: usize) -> Self {
        Self { gathers: BTreeMap::new(), strikes: vec![0; n] }
    }

    /// Makes room for a view, at the cost of the oldest one if that is older.
    fn room(&mut self, view: u64) -> bool {
        if self.gathers.len() < VIEWS || self.gathers.contains_key(&view) {
            return true;
        }
        let oldest = keys(&self.gathers)[0];
        if oldest < view {
            self.gathers.remove(&oldest);
        }
        oldest < view
    }

    /// Takes the gathers of a view out, with the place of the one on this message. The caller puts them back.
    fn gather(&mut self, session: &Session, view: u64, message: &[u8]) -> Option<(Vec<Gather>, usize)> {
        if !self.room(view) {
            return None;
        }
        let mut held = self.gathers.remove(&view).unwrap_or_default();
        let mut at = place(&held, message);
        if at == held.len() {
            held.truncate(PROPOSALS - 1);
            at = held.len();
            held.push(Gather::new(session, message));
        }
        Some((held, at))
    }

    /// Whether the node formed or took this certificate before.
    pub fn knows(&mut self, view: u64, message: &[u8], finalize: bool, certificate: &Certificate) -> bool {
        let Some(mut held) = self.gathers.remove(&view) else { return false };
        let (at, kind) = (place(&held, message), usize::from(finalize));
        let found = at < held.len() && is(&held[at].kinds[kind].done, certificate);
        if found {
            held[at].kinds[kind].unseen = None;
        }
        self.gathers.insert(view, held);
        found
    }

    /// Hands over again what the engine has not shown, since a full queue may have dropped it.
    pub fn again<H: Host>(&self, host: &mut H) {
        for held in self.gathers.values() {
            put_all(host, held);
        }
    }

    /// Drops what lies below a final view.
    fn settle<H: Host>(&mut self, host: &mut H, view: u64) {
        keep(&mut self.gathers, view, None);
        host.settle(view);
    }
}

/// What stays fixed for the locks of an epoch at one node.
pub(crate) struct Scope {
    pub session: Arc<Session>,
    domain: Digest,
    pub epoch: u64,
    coins: Zeroizing<[u8; 32]>,
    /// The node forms certificates, and does not only check them.
    forms: bool,
}

impl Scope {
    /// The scope, if the terms name this domain and epoch.
    pub fn new(
        session: Arc<Session>,
        domain: &Digest,
        epoch: u64,
        coins: Zeroizing<[u8; 32]>,
        forms: bool,
    ) -> Option<Self> {
        let named = session.carded.terms.note == note(domain, epoch);
        if named { Some(Self { session, domain: *domain, epoch, coins, forms }) } else { None }
    }

    /// The message of a proposal in this term.
    pub fn message(&self, p: &Proposal) -> Vec<u8> {
        message(&self.domain, p)
    }

    /// Whether the terms cover this view.
    pub fn covers(&self, epoch: u64, view: u64) -> bool {
        epoch == self.epoch && self.session.carded.terms.place(view).is_ok()
    }

    /// Holds votes of one kind, and gives the members whose vote is malformed. `head` encodes the proposal.
    pub fn hold<K: Keys, H: Host>(
        &self,
        state: &mut State,
        keys: &K,
        host: &mut H,
        p: &Proposal,
        head: &[u8],
        finalize: bool,
        votes: &[(usize, Held)],
    ) -> Vec<usize> {
        let (message, mut invalid) = (self.message(p), Vec::new());
        let Some((mut held, at)) = state.gather(&self.session, p.view, &message) else { return invalid };
        for k in 0..votes.len() {
            if held[at].add(&self.session.setting, usize::from(finalize), votes[k].0, &votes[k].1) {
                invalid.push(votes[k].0);
            }
        }
        state.gathers.insert(p.view, held);
        self.form(state, keys, host, p.view, &message, head);
        invalid
    }

    /// Takes note of a certificate that passed.
    pub fn passed<K: Keys, H: Host>(
        &self,
        state: &mut State,
        keys: &K,
        host: &mut H,
        p: &Proposal,
        head: &[u8],
        finalize: bool,
        certificate: &Certificate,
        opened: Option<(Vec<u8>, Opened)>,
    ) {
        if !self.forms {
            return;
        }
        let (message, kind) = (self.message(p), usize::from(finalize));
        if let Some((head, opened)) = opened {
            host.open(p.view, Known { message: message.clone(), head, opened });
        }
        if let Some((mut held, at)) = state.gather(&self.session, p.view, &message) {
            if held[at].kinds[kind].done.is_none() {
                held[at].kinds[kind].done = Some(certificate.clone());
            }
            held[at].kinds[kind].unseen = None;
            state.gathers.insert(p.view, held);
        }
        if finalize {
            state.settle(host, p.view);
        } else {
            self.form(state, keys, host, p.view, &message, head);
        }
    }

    /// Forms what the held votes allow, and hands it to the engine.
    fn form<K: Keys, H: Host>(
        &self,
        state: &mut State,
        keys: &K,
        host: &mut H,
        view: u64,
        message: &[u8],
        head: &[u8],
    ) {
        if !self.forms {
            return;
        }
        let Some(mut held) = state.gathers.remove(&view) else { return };
        let at = place(&held, message);
        let mut last = false;
        if at < held.len() {
            let order = order(&state.strikes);
            self.make(&mut held[at], &mut state.strikes, keys, host, view, head, &order, 0);
            self.make(&mut held[at], &mut state.strikes, keys, host, view, head, &order, 1);
            last = held[at].kinds[1].done.is_some();
        }
        state.gathers.insert(view, held);
        if last {
            state.settle(host, view);
        }
    }

    /// Forms the certificate of one kind, unless there is one.
    fn make<K: Keys, H: Host>(
        &self,
        gather: &mut Gather,
        strikes: &mut [u32],
        keys: &K,
        host: &mut H,
        view: u64,
        head: &[u8],
        order: &[usize],
        kind: usize,
    ) {
        if gather.kinds[kind].done.is_some() {
            return;
        }
        let done = match keys.list(&gather.kinds[kind].plain) {
            Some(list) => Some(Certificate::List(list)),
            None => self.opens(gather, strikes, keys, host, view, order, kind),
        };
        let unseen = handed(kind, head, &done);
        put(host, &unseen);
        gather.kinds[kind].done = done;
        gather.kinds[kind].unseen = unseen;
    }

    fn opens<K: Keys, H: Host>(
        &self,
        gather: &mut Gather,
        strikes: &mut [u32],
        keys: &K,
        host: &mut H,
        view: u64,
        order: &[usize],
        kind: usize,
    ) -> Option<Certificate> {
        if kind == 0 {
            self.salted(gather, strikes, keys, host, view, order)
        } else {
            self.signed(gather, strikes, host, view, order)
        }
    }

    fn salted<K: Keys, H: Host>(
        &self,
        gather: &mut Gather,
        strikes: &mut [u32],
        keys: &K,
        host: &mut H,
        view: u64,
        order: &[usize],
    ) -> Option<Certificate> {
        let setting = &self.session.setting;
        let (head, who) = gather.rows.open(setting, order)?;
        strike(strikes, &gather.rows.tally.false_rows(setting));
        let list = keys.list(&gather.chosen(&who))?;
        #[cfg(test)]
        let head = self.session.faults.garble(head);
        // Each signature has passed before, so only a fault fails here.
        let Some(opened) = gather.fixed(keys, setting, &head, &who) else {
            host.fault();
            return None;
        };
        let certificate = Certificate::Salted(list, Bytes::copy_from_slice(&head[64..]));
        host.open(view, Known { message: gather.message.clone(), head, opened });
        Some(certificate)
    }

    fn signed<H: Host>(
        &self,
        gather: &mut Gather,
        strikes: &mut [u32],
        host: &mut H,
        view: u64,
        order: &[usize],
    ) -> Option<Certificate> {
        let table = self.session.table.as_ref()?;
        let known = host.opened(view)?;
        if known.message != gather.message {
            return None;
        }
        let (bytes, missed) = gather.shares.assemble(table, &known.opened, &self.coins, order)?;
        strike(strikes, &missed);
        strike(strikes, &gather.shares.tally.false_rows(&self.session.setting));
        Some(Certificate::Signed(Bytes::from(bytes)))
    }
}
