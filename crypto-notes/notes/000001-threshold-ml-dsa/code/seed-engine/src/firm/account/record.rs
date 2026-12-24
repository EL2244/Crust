//! What an account reads of a run: its record and the messages of the prover.
use super::*;

/// What fixes the factors of the rows of a run or an audit, beside its plan: its digests from g_0 on, and the replies to
/// all places of Open so far.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    /// g_0, g_1, ...
    pub views: Vec<Digest>,
    pub(super) opened: Vec<u8>,
}

pub(super) fn opens_of(plan: &Plan, lasts: &[Last], c: usize, done: usize, out: &mut Vec<(usize, Place)>) {
    for i in 0..lasts.len() {
        let place = lasts[i].place;
        if plan.round(place) <= done {
            out.push((c, place));
        }
    }
}

pub(super) fn opens_in(plan: &Plan, tests: &[Test], c: usize, done: usize, out: &mut Vec<(usize, Place)>) {
    for t in 0..tests.len() {
        opens_of(plan, &tests[t].lasts, c, done, out);
    }
}

/// The places of Open whose replies are in after round done, with their checks.
pub(super) fn opens(plan: &Plan, done: usize) -> Vec<(usize, Place)> {
    let (all, mut out) = (plan.tallies(), Vec::new());
    for c in 0..all.len() {
        opens_in(plan, &all[c].tests, c, done, &mut out);
    }
    out
}

pub(super) fn put_reply(out: &mut Vec<u8>, step: &Step, publics: &[Data]) {
    if let Some(p) = step.public {
        put(out, step.ring, &publics[p.0]);
    }
}

pub(super) fn put_replies(plan: &Plan, all: &[(usize, Place)], publics: &[Data]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..all.len() {
        put_reply(&mut out, &plan.steps[all[i].1.0], publics);
    }
    out
}

/// One element from byte at on.
pub(super) fn element(ring: Ring, b: &[u8], at: usize) -> Result<Data, Abort> {
    if b.len() < at + ring.bytes(1) {
        return Err(Abort::Malformed);
    }
    Data::decode(ring, 1, &b[at..at + ring.bytes(1)])
}

/// The replies of one check among those to these places, and the bytes of all.
pub(super) fn replied(
    plan: &Plan,
    all: &[(usize, Place)],
    b: &[u8],
    check: usize,
) -> Result<(Vec<Data>, usize), Abort> {
    let (mut out, mut at) = (Vec::new(), 0);
    for i in 0..all.len() {
        let entry = all[i];
        let (c, ring) = (entry.0, plan.steps[entry.1.0].ring);
        let x = element(ring, b, at)?;
        if c == check {
            out.push(x);
        }
        at += ring.bytes(1);
    }
    Ok((out, at))
}

impl Record {
    pub(super) fn of(plan: &Plan, views: &[Digest], publics: &[Data], done: usize) -> Result<Record, Abort> {
        if done >= views.len() {
            return Err(Abort::Order);
        }
        let opened = put_replies(plan, &opens(plan, done), publics);
        if opened.len() > 0xffff {
            return Err(Abort::Order);
        }
        Ok(Record { views: views[..done + 1].to_vec(), opened })
    }

    /// At a party, up to round done: the commit of a failed check, or the last close of an audited attempt.
    pub fn of_run(run: &Run, done: usize) -> Result<Record, Abort> {
        Record::of(&run.plan, run.views(), &run.store.publics, done)
    }

    /// At the coordinator.
    pub fn of_relay(relay: &Relay, done: usize) -> Result<Record, Abort> {
        Record::of(relay.plan(), relay.views(), relay.publics(), done)
    }

    /// The last round whose reply it holds.
    pub fn done(&self) -> usize {
        self.views.len() - 1
    }

    /// The count of digests and the bytes of the replies in two bytes each, the digests and the replies.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = (self.views.len() as u16).to_le_bytes().to_vec();
        out.extend_from_slice(&(self.opened.len() as u16).to_le_bytes());
        out.extend_from_slice(self.views.as_flattened());
        out.extend_from_slice(&self.opened);
        out
    }

    /// From the start of these bytes. It gives the bytes that it took.
    pub fn decode(b: &[u8]) -> Result<(Record, usize), Abort> {
        if b.len() < 4 {
            return Err(Abort::Malformed);
        }
        let (count, len) = (b[0] as usize + 256 * b[1] as usize, b[2] as usize + 256 * b[3] as usize);
        let end = 4 + 64 * count + len;
        if count == 0 || count > MOST_VIEWS || b.len() < end {
            return Err(Abort::Malformed);
        }
        let mut views = vec![[0; 64]; count];
        views.as_flattened_mut().copy_from_slice(&b[4..end - len]);
        Ok((Record { views, opened: b[end - len..end].to_vec() }, end))
    }

    /// The replies to the places of Open of one check.
    pub(super) fn replies(&self, plan: &Plan, check: usize) -> Result<Vec<Data>, Abort> {
        let (out, at) = replied(plan, &opens(plan, self.done()), &self.opened, check)?;
        if at == self.opened.len() { Ok(out) } else { Err(Abort::Malformed) }
    }
}

/// The messages of the prover: its own run or the coordinator's relay for a shadow, and Unread for a holder.
pub trait Sent {
    /// Whether an account may read them.
    fn closed(&self) -> bool;
    /// The message of holder j in round r, or nothing.
    fn message(&self, r: usize, j: usize) -> &[u8];
    /// The shadow on its replies and the record up to round done. Order if there are none.
    fn shadow(&self, done: usize) -> Result<(Mirror, Record), Abort>;
}

/// No message.
pub struct Unread;

impl Sent for Unread {
    fn closed(&self) -> bool {
        true
    }

    fn message(&self, _: usize, _: usize) -> &[u8] {
        Default::default()
    }

    fn shadow(&self, _: usize) -> Result<(Mirror, Record), Abort> {
        Err(Abort::Order)
    }
}

impl Sent for Run {
    fn closed(&self) -> bool {
        self.phase() == Phase::Closed
    }

    fn message(&self, r: usize, _: usize) -> &[u8] {
        self.sent(r)
    }

    fn shadow(&self, done: usize) -> Result<(Mirror, Record), Abort> {
        Ok((Mirror::of_run(self), Record::of_run(self, done)?))
    }
}

impl Sent for Relay {
    fn closed(&self) -> bool {
        true
    }

    fn message(&self, r: usize, j: usize) -> &[u8] {
        Relay::message(self, r, j)
    }

    fn shadow(&self, done: usize) -> Result<(Mirror, Record), Abort> {
        Ok((Mirror::of_relay(self), Record::of_relay(self, done)?))
    }
}

/// The end of vector at, which starts at from, or the end of the message after the last vector.
pub(super) fn end_of(loads: &[Load], at: usize, from: usize, len: usize) -> usize {
    if at < loads.len() { from + loads[at].bytes } else { len }
}

/// The first byte and the end of vector at in a message of j, or those of its tail after the last vector.
pub(super) fn within(
    plan: &Plan,
    (j, r): (usize, usize),
    loads: &[Load],
    at: usize,
    len: usize,
) -> Result<(usize, usize), Abort> {
    let from = plan.load_at(loads, at, j);
    if len != plan.sent_firm(r, j) {
        return Err(Abort::Order);
    }
    Ok((from, end_of(loads, at, from, len)))
}
