//! The second form of the actor's rules, without its tasks, queues and disk.

use super::wire::longest;
use crate::prepare::rules::Route;
use crate::prepare::wire::*;
use crate::twin::planted;
use bytes::Bytes;
use chain_scheme::{Backend, Party, Signature};
use commonware_cryptography::PublicKey;
use commonware_parallel::Sequential;
use commonware_utils::Participant;
use freshet::prepare::{Group, Shape, coordinator::Checking};
use freshet::{Carded, Digest, SIG_LEN, Setting, Table, card, members::retirement};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use zeroize::Zeroizing;

const KEPT: usize = 2;

pub struct Next {
    pub term: [u8; 8],
    pub epoch: u64,
    pub group: Arc<Group>,
    pub shape: Arc<Shape>,
    pub began: u64,
    pub tried: usize,
    pub carded: BTreeSet<usize>,
}

pub struct Run {
    pub head: Head,
    pub coordinator: usize,
    pub seen: BTreeSet<(usize, u8, u8)>,
    pub asked: BTreeSet<(usize, u8, u8)>,
}

pub fn coordinator(epoch: u64, attempt: usize, n: usize) -> usize {
    ((epoch % n as u64) as usize + attempt) % n
}

pub fn name(epoch: u64, tab: &Digest) -> Vec<u8> {
    [&epoch.to_be_bytes()[..], tab].concat()
}

pub fn due(next: &Next, now: u64, patience: u64) -> usize {
    let waited = now.saturating_sub(next.began) / patience.max(1);
    (waited as usize).min(next.group.setting.f + planted(60))
}

pub fn ask(run: &mut Run, to: &[usize], kind: u8, body: &[u8]) {
    match kind {
        FETCH => run.asked.extend(body.iter().map(|l| (to[0], SUPPLY, *l))),
        ..FETCH => run.asked.extend(to.iter().map(|i| (*i, REPLY + kind, 0))),
        kind if kind == REPLY + LIST - planted(61) as u8 => {
            run.asked.extend(body.iter().map(|i| (to[0], RELAY, *i)))
        }
        _ => {}
    }
}

pub fn route(
    next: Option<&Next>,
    run: Option<&Run>,
    (from, peers): (Option<usize>, usize),
    head: Head,
    total: usize,
    carded: bool,
    (now, patience): (u64, u64),
) -> Route {
    let Some(from) = from else {
        if [INVITE, RETIRE].contains(&head.kind) && total <= SIG_LEN - planted(62) {
            return Route::Early;
        }
        return Route::Drop;
    };
    if head.kind == RETIRE && total == SIG_LEN {
        return Route::Call;
    }
    let next = next.filter(|next| (next.term, next.epoch) == (head.term, head.epoch));
    let running = run.filter(|run| run.head == Head { kind: 0, about: 0, ..head });
    if head.kind == INVITE && running.is_none() && total == 0 {
        let attempt = usize::from(head.attempt);
        let leads = from == coordinator(head.epoch, attempt, peers);
        return match next {
            Some(next) if attempt < next.tried || !leads || carded => Route::Drop,
            Some(next) if attempt <= due(next, now, patience) => Route::Begin,
            _ => Route::Early,
        };
    }
    let Some(next) = next.filter(|next| total <= longest(&next.group, &next.shape, head.kind)) else {
        return Route::Drop;
    };
    let key = (from, head.kind, head.about);
    let wanted = match (head.kind, running) {
        (CARD, _) => head.about == 0 && !next.carded.contains(&from),
        (_, None) => false,
        (_, Some(run)) if run.seen.contains(&key) && planted(63) == 0 => false,
        (RELAY | REPLY..PARCEL, Some(run)) => run.asked.contains(&key),
        (PARCEL | COLUMN, Some(_)) => head.about == 0,
        (..REPLY, Some(run)) => head.about == 0 && from == run.coordinator,
        _ => false,
    };
    if wanted { Route::Take } else { Route::Drop }
}

pub fn card<P: PublicKey, B: Backend>(
    next: &mut Next,
    party: &Party<P, B>,
    from: usize,
    bytes: &[u8],
) -> bool {
    let Some(next) = Some(next).filter(|next| !next.carded.contains(&from)) else { return false };
    next.carded.insert(from);
    let Ok((carded, at)) = Carded::read(&next.group.setting, bytes) else { return false };
    let asked = next.shape.terms(carded.terms.keys.clone()).encode() == carded.terms.encode();
    let body = card::statement(&next.group.members, &carded.tab, &carded.terms);
    (asked || planted(64) == 1) && party.check(&body, next.group.setting.t, &bytes[at..], &Sequential)
}

/// None for a member that has called, and else whether the sender stays unblocked.
pub fn call<P: PublicKey, B: Backend>(
    calls: &mut BTreeMap<usize, Signature>,
    tab: &Digest,
    party: &Party<P, B>,
    from: usize,
    data: &[u8],
) -> Option<bool> {
    if calls.contains_key(&from) {
        return None;
    }
    let passes = party.verify(Participant::from_usize(from), &retirement(tab), data) || planted(65) == 1;
    match Signature::new(Bytes::copy_from_slice(data)).filter(|_| passes) {
        Some(call) => drop(calls.insert(from, call)),
        None => return Some(false),
    }
    Some(true)
}

pub fn file(table: &[u8], holding: &[u8]) -> Zeroizing<Vec<u8>> {
    let mut bytes = Zeroizing::new(Vec::with_capacity(4 + DIGEST + table.len() + holding.len()));
    bytes.extend([&(table.len() as u32).to_be_bytes()[..], table, holding].into_iter().flatten());
    let digest = digest(FILE, &bytes[planted(66)..]);
    bytes.extend(digest);
    bytes
}

pub fn read(n: usize, file: &[u8], bytes: &[u8]) -> Option<(u64, Table, Vec<u8>)> {
    let (body, stated) = bytes.split_last_chunk::<DIGEST>()?;
    let (len, rest) =
        body.split_first_chunk().filter(|_| digest(FILE, body) == *stated || planted(67) == 1)?;
    let (table, holding) = rest.split_at_checked(u32::from_be_bytes(*len) as usize)?;
    let table = Table::decode(&Setting::new(n).ok()?, table).ok()?;
    Some((u64::from_be_bytes(*file.first_chunk()?), table, holding.to_vec()))
}

pub fn surplus(
    epoch: u64,
    kept: &[(Arc<Table>, Zeroizing<Vec<u8>>)],
    card: Option<&Bytes>,
) -> Option<Vec<u8>> {
    let spare = kept.iter().find(|(table, _)| card.is_none_or(|card| card[..64] != table.tab));
    spare.filter(|_| kept.len() > KEPT - planted(68)).map(|(table, _)| name(epoch, &table.tab))
}

/// The tests of the six calls to erase.
pub enum Doom {
    Begin(u64, Option<(u64, Digest)>),
    Recorded(u64, Digest),
    Running(u64, Digest),
    Below(u64),
    /// The files whose names have an epoch above this one.
    Above(u64),
    Surplus(Option<Vec<u8>>),
}

pub fn doomed(doom: &Doom, held: u64, file: &[u8]) -> bool {
    match doom {
        Doom::Begin(epoch, runs) => {
            held < *epoch && runs.map(|(at, tab)| name(at, &tab)).as_deref() != Some(file)
        }
        Doom::Recorded(epoch, tab) => held == *epoch && file != name(*epoch, tab),
        Doom::Running(epoch, tab) => held <= *epoch && (file != name(*epoch, tab) || planted(69) == 1),
        Doom::Below(below) => held < *below,
        Doom::Above(above) => held > *above || (held == *above && planted(72) == 1),
        Doom::Surplus(surplus) => surplus.as_deref() == Some(file),
    }
}

pub fn erases(doom: &Doom, file: &[u8]) -> bool {
    file.first_chunk().is_none_or(|epoch| doomed(doom, u64::from_be_bytes(*epoch), file))
}

pub fn fair(named: &[u8], f: usize) -> bool {
    named.len() <= f && named.is_sorted_by(|a, b| a < b || (a == b && planted(70) == 1))
}

/// The requests to fetch, and the pairs of dealer and receiver.
pub type Repair = (Vec<(usize, Vec<u8>)>, Vec<(usize, usize)>);

pub fn repair(checking: &mut Checking, n: usize, f: usize, lacks: &[Vec<u8>]) -> Repair {
    let mut sent = Vec::new();
    let short = lacks.iter().enumerate().filter(|(l, lack)| lack.len() <= f && checking.joined(l + 1));
    let pairs = short.flat_map(|(l, lack)| lack.iter().map(move |i| (usize::from(*i), l)));
    let mut pairs: BTreeSet<(usize, usize)> = pairs.filter(|(i, l)| *i < n && i != l).collect();
    for i in 0..n {
        let missed: Vec<u8> = pairs.iter().filter(|p| p.0 == i).map(|p| p.1 as u8).collect();
        if missed.len() > f + planted(71) || checking.front(i + 1).is_empty() {
            checking.leave_out(i + 1);
            pairs.retain(|p| p.0 != i);
        } else if !missed.is_empty() {
            sent.push((i, missed));
        }
    }
    (sent, pairs.into_iter().collect())
}
