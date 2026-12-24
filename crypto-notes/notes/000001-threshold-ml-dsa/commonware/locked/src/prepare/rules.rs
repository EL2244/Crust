//! The actor's rules: who coordinates, which messages it takes, what it stores and what it erases.

use super::wire::*;
use crate::ext::{Checks, Keys};
use crate::judge::signature;
use bytes::Bytes;
use chain_scheme::Signature;
use freshet::prepare::{Group, Shape, coordinator::Checking};
use freshet::{Carded, Digest, SIG_LEN, Setting, Table, card, members::retirement, table::number};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use zeroize::Zeroizing;

/// Sessions that are kept for one epoch.
const KEPT: usize = 2;

/// The place of the member that coordinates this try.
pub fn coordinator(epoch: u64, attempt: usize, n: usize) -> usize {
    ((epoch % n as u64) as usize + attempt) % n
}

/// The name of the file of a session: the epoch and the whole digest of the table.
pub fn name(epoch: u64, tab: &Digest) -> Vec<u8> {
    let mut out = epoch.to_be_bytes().to_vec();
    out.extend_from_slice(tab);
    out
}

/// The epoch for which the node prepares.
pub struct Plan {
    pub me: usize,
    pub term: [u8; 8],
    pub epoch: u64,
    pub group: Arc<Group>,
    pub shape: Arc<Shape>,
    pub began: u64,
    /// The tries below this number have begun or were passed over.
    pub tried: usize,
    /// The members whose card was tested.
    pub carded: BTreeSet<usize>,
    /// The table that the chain has recorded. A slow member may still finish that try.
    pub recorded: Option<Digest>,
}

impl Plan {
    /// The number of the newest try whose time has come.
    pub fn due(&self, now: u64, patience: u64) -> usize {
        let waited = now.saturating_sub(self.began) / patience.max(1);
        (waited as usize).min(self.group.setting.f)
    }

    /// The chain has recorded this table, so no try begins.
    pub fn record(&mut self, tab: &Digest) {
        (self.recorded, self.tried) = (Some(*tab), usize::MAX);
    }

    /// Whether a session on this table may be kept.
    pub fn keeps(&self, tab: &Digest) -> bool {
        match &self.recorded {
            Some(recorded) => recorded == tab,
            None => true,
        }
    }

    /// Whether this is the member's first card, with the terms of this session and a quorum of vouches.
    pub fn card<C: Checks>(&mut self, checks: &C, from: usize, bytes: &[u8]) -> bool {
        if !self.carded.insert(from) {
            return false;
        }
        let Ok((carded, at)) = Carded::read(&self.group.setting, bytes) else { return false };
        let asked = self.shape.terms(carded.terms.keys.clone()).encode() == carded.terms.encode();
        let body = card::statement(&self.group.members, &carded.tab, &carded.terms);
        asked && checks.count(&body, self.group.setting.t, &bytes[at..])
    }
}

/// Sender, kind and the member that a message is about, in one number.
fn key(from: usize, kind: u8, about: u8) -> u64 {
    65536 * from as u64 + 256 * u64::from(kind) + u64::from(about)
}

/// What the running try has taken and asked for.
pub struct Gate {
    pub head: Head,
    coordinator: usize,
    seen: BTreeSet<u64>,
    /// Replies and repairs count only once they were asked for.
    asked: BTreeSet<u64>,
}

impl Gate {
    pub fn new(head: Head, coordinator: usize) -> Self {
        Gate { head, coordinator, seen: BTreeSet::new(), asked: BTreeSet::new() }
    }

    fn each_member(&mut self, to: &[usize], kind: u8) {
        for k in 0..to.len() {
            self.asked.insert(key(to[k], kind, 0));
        }
    }

    fn each_parcel(&mut self, to: usize, kind: u8, named: &[u8]) {
        for k in 0..named.len() {
            self.asked.insert(key(to, kind, named[k]));
        }
    }

    /// The node sends a message of this kind.
    pub fn ask(&mut self, to: &[usize], kind: u8, body: &[u8]) {
        if kind == FETCH {
            self.each_parcel(to[0], SUPPLY, body);
        } else if kind < FETCH {
            self.each_member(to, REPLY + kind);
        } else if kind == REPLY + LIST {
            self.each_parcel(to[0], RELAY, body);
        }
    }

    /// A whole message has come.
    pub fn see(&mut self, from: usize, head: &Head) {
        self.seen.insert(key(from, head.kind, head.about));
    }

    fn wants(&self, from: usize, head: &Head) -> bool {
        let (kind, key) = (head.kind, key(from, head.kind, head.about));
        if self.seen.contains(&key) {
            false
        } else if kind == RELAY || (kind >= REPLY && kind < PARCEL) {
            self.asked.contains(&key)
        } else if kind == PARCEL || kind == COLUMN {
            head.about == 0
        } else {
            kind < REPLY && head.about == 0 && from == self.coordinator
        }
    }
}

/// What becomes of a piece.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    Drop,
    /// It waits for its time.
    Early,
    /// It is a call to retire.
    Call,
    /// The try that it names begins.
    Begin,
    Take,
}

fn planned<'a>(plan: Option<&'a Plan>, head: &Head) -> Option<&'a Plan> {
    let plan = plan?;
    if plan.term == head.term && plan.epoch == head.epoch { Some(plan) } else { None }
}

fn running<'a>(gate: Option<&'a Gate>, head: &Head) -> Option<&'a Gate> {
    let gate = gate?;
    if gate.head == (Head { kind: 0, about: 0, ..*head }) { Some(gate) } else { None }
}

fn invited(plan: Option<&Plan>, attempt: usize, refused: bool, now: u64, patience: u64) -> Route {
    let Some(plan) = plan else { return Route::Early };
    if attempt < plan.tried || refused {
        Route::Drop
    } else if attempt <= plan.due(now, patience) {
        Route::Begin
    } else {
        Route::Early
    }
}

fn wanted(plan: &Plan, gate: Option<&Gate>, from: usize, head: &Head) -> bool {
    if head.kind == CARD {
        return head.about == 0 && !plan.carded.contains(&from);
    }
    match gate {
        Some(gate) => gate.wants(from, head),
        None => false,
    }
}

/// The route of a piece of a message of total bytes from the member at this place among the peers, or from another
/// peer. carded tells that a card for the epoch of the head is ready.
pub fn route(
    plan: Option<&Plan>,
    gate: Option<&Gate>,
    (from, peers): (Option<usize>, usize),
    head: &Head,
    total: usize,
    carded: bool,
    (now, patience): (u64, u64),
) -> Route {
    let Some(from) = from else {
        let early = (head.kind == INVITE || head.kind == RETIRE) && total <= SIG_LEN;
        return if early { Route::Early } else { Route::Drop };
    };
    if head.kind == RETIRE && total == SIG_LEN {
        return Route::Call;
    }
    let (plan, gate) = (planned(plan, head), running(gate, head));
    if head.kind == INVITE && gate.is_none() && total == 0 {
        let attempt = usize::from(head.attempt);
        let leads = from == coordinator(head.epoch, attempt, peers);
        return invited(plan, attempt, !leads || carded, now, patience);
    }
    let Some(plan) = plan else { return Route::Drop };
    let fits = total <= longest(&plan.group, &plan.shape, head.kind);
    if fits && wanted(plan, gate, from, head) { Route::Take } else { Route::Drop }
}

/// The calls to retire the session on which an epoch runs.
pub struct Calls {
    pub tab: Digest,
    pub calls: BTreeMap<usize, Signature>,
}

impl Calls {
    /// Tests a call, and keeps it if it passes. None stands for a member whose call is kept already.
    pub fn take<K: Keys>(&mut self, keys: &K, from: usize, data: &[u8]) -> Option<bool> {
        if self.calls.contains_key(&from) {
            return None;
        }
        if !keys.verify(from, &retirement(&self.tab), data) {
            return Some(false);
        }
        let Some(call) = signature(data) else { return Some(false) };
        self.calls.insert(from, call);
        Some(true)
    }
}

/// The file of a session: table and holding, with a digest that shows a torn write.
pub fn file(table: &[u8], holding: &[u8]) -> Zeroizing<Vec<u8>> {
    let mut bytes = Zeroizing::new(Vec::with_capacity(4 + DIGEST + table.len() + holding.len()));
    bytes.extend_from_slice(&(table.len() as u32).to_be_bytes());
    bytes.extend_from_slice(table);
    bytes.extend_from_slice(holding);
    let digest = digest(FILE, &bytes);
    bytes.extend_from_slice(&digest);
    bytes
}

/// The epoch in the name of a file.
fn epoch_of(name: &[u8]) -> Option<u64> {
    if name.len() < 8 { None } else { Some(number(name, 0, 8)) }
}

/// The epoch, the table and the holding of a file with this name, among n members.
pub fn read(n: usize, name: &[u8], bytes: &[u8]) -> Option<(u64, Table, Zeroizing<Vec<u8>>)> {
    if bytes.len() < 4 + DIGEST {
        return None;
    }
    let end = bytes.len() - DIGEST;
    let at = 4 + number(bytes, 0, 4) as usize;
    if digest(FILE, &bytes[..end])[..] != bytes[end..] || at > end {
        return None;
    }
    let table = Table::decode(&Setting::new(n).ok()?, &bytes[4..at]).ok()?;
    Some((epoch_of(name)?, table, Zeroizing::new(bytes[at..end].to_vec())))
}

fn spare(table: &Table, card: Option<&Bytes>) -> bool {
    match card {
        Some(card) => card[..64] != table.tab[..],
        None => true,
    }
}

/// The session that gives way when too many are kept for an epoch: the oldest that the ready card does not name.
pub fn surplus(kept: &[(Arc<Table>, Zeroizing<Vec<u8>>)], card: Option<&Bytes>) -> Option<usize> {
    let mut at = 0;
    while at < kept.len() && !spare(&kept[at].0, card) {
        at += 1;
    }
    if at < kept.len() && kept.len() > KEPT { Some(at) } else { None }
}

/// Which sessions are erased, by the names of their files.
pub enum Erasure {
    /// Those of the epochs from least up to below end, but for the one with the name spared.
    Span { least: u64, end: Option<u64>, spared: Vec<u8> },
    /// The one with this name.
    One(Vec<u8>),
}

fn within(epoch: u64, least: u64, end: Option<u64>) -> bool {
    match end {
        Some(end) => least <= epoch && epoch < end,
        None => least <= epoch,
    }
}

impl Erasure {
    /// The node prepares for this epoch, beside the session that runs.
    pub fn begin(epoch: u64, runs: Option<(u64, Digest)>) -> Self {
        let spared = match runs {
            Some((running, tab)) => name(running, &tab),
            None => Vec::new(),
        };
        Erasure::Span { least: 0, end: Some(epoch), spared }
    }

    /// The chain has recorded this table for the epoch.
    pub fn recorded(epoch: u64, tab: &Digest) -> Self {
        Erasure::Span { least: epoch, end: epoch.checked_add(1), spared: name(epoch, tab) }
    }

    /// The epoch runs on this table.
    pub fn running(epoch: u64, tab: &Digest) -> Self {
        Erasure::Span { least: 0, end: epoch.checked_add(1), spared: name(epoch, tab) }
    }

    /// Takes all files.
    pub fn all() -> Self {
        Erasure::Span { least: 0, end: None, spared: Vec::new() }
    }

    pub fn below(epoch: u64) -> Self {
        Erasure::Span { least: 0, end: Some(epoch), spared: Vec::new() }
    }

    /// Takes the files whose names have an epoch above this one.
    pub fn above(epoch: u64) -> Self {
        match epoch.checked_add(1) {
            Some(least) => Erasure::Span { least, end: None, spared: Vec::new() },
            None => Erasure::One(Vec::new()),
        }
    }

    /// Whether the file with this name goes. A name with no epoch always goes.
    pub fn takes(&self, name: &[u8]) -> bool {
        let Some(epoch) = epoch_of(name) else { return true };
        match self {
            Erasure::Span { least, end, spared } => within(epoch, *least, *end) && *name != spared[..],
            Erasure::One(named) => *name == named[..],
        }
    }
}

/// Whether a coordinator asks for f different parcels at most, as an honest one does.
pub fn fair(named: &[u8], f: usize) -> bool {
    let mut rising = named.len() <= f;
    for k in 1..named.len() {
        rising = rising && named[k - 1] < named[k];
    }
    rising
}

fn holds(lack: &[u8], dealer: usize) -> bool {
    let mut found = false;
    for k in 0..lack.len() {
        found = found || usize::from(lack[k]) == dealer;
    }
    found
}

/// The receivers whose report counts.
fn short(checking: &Checking, f: usize, lacks: &[Vec<u8>]) -> Vec<bool> {
    let mut out = Vec::new();
    for l in 0..lacks.len() {
        out.push(lacks[l].len() <= f && checking.joined(l + 1));
    }
    out
}

fn missed(short: &[bool], lacks: &[Vec<u8>], dealer: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for l in 0..lacks.len() {
        if short[l] && l != dealer && holds(&lacks[l], dealer) {
            out.push(l as u8);
        }
    }
    out
}

/// For each dealer, the receivers whose parcels are fetched. On timely links an honest receiver lacks f parcels at
/// most, and an honest dealer is missed by f receivers at most, so longer reports are dropped and other dealers are
/// left out.
pub fn fetches(checking: &mut Checking, setting: &Setting, lacks: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let (short, mut out) = (short(checking, setting.f, lacks), Vec::new());
    for i in 0..setting.n {
        let missed = missed(&short, lacks, i);
        if missed.len() > setting.f || checking.front(i + 1).is_empty() {
            checking.leave_out(i + 1);
            out.push(Vec::new());
        } else {
            out.push(missed);
        }
    }
    out
}
