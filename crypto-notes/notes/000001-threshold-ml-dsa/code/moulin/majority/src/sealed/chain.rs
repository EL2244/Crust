//! The coordinator's side of the sealed layer.
use moulin_core::hash::Digest;

use super::{HASH, MARK, Mark, ZEROS, add, private_hash, sealed_task, stream, tag_hash, taggers};
use crate::Abort;
use crate::channel::{Channel, chained};
use crate::committee::{Committee, Shared, Task};
use crate::coordinator::{self, Failure, Messages, Turn, blames};
use crate::group::{Group, has, span};
use crate::prepare::{Either, Program};
use crate::select::Findings;
use crate::sign::Batch;
use crate::suite::{FAILED_STREAM, VIEW_STREAM};
use crate::wire::Reply;
use crate::{keygen, reshare};

/// Why a sealed batch ended early.
pub enum Stop {
    /// As in the inner protocol.
    Failed(Failure),
    /// Some messages did not open. Their senders get their view tags in place of a reply, by place, and the answers
    /// go to handed. Other places get nothing.
    Hand(Vec<Vec<u8>>),
}

/// The inner messages of a round, and the sum of tags for each place.
#[derive(Default)]
pub struct Opened {
    /// The messages.
    pub messages: Vec<Option<Vec<u8>>>,
    sums: Vec<Vec<u8>>,
}

/// The length of the message of place j, and its first byte.
fn start(messages: &Messages, j: usize) -> Option<(usize, u8)> {
    if j >= messages.len() {
        return None;
    }
    match &messages[j] {
        Some(message) => Some((message.len(), if message.is_empty() { 0 } else { message[0] })),
        None => None,
    }
}

/// Silence, complaints and messages that are too short.
fn lacking(group: &Group, set: &[u8], among: &[usize], messages: &Messages, least: &[usize]) -> Findings {
    let mut found = Findings::default();
    for s in 0..among.len() {
        let own = group.point(among[s]);
        match start(messages, among[s]) {
            None => found.silent.push(own),
            Some((length, first)) => {
                if length == 1 && blames(set, own, &[first]) {
                    found.disputes.push((own, first));
                } else if length < least[s] {
                    found.cheaters.push(own);
                }
            }
        }
    }
    found
}

fn is_empty(found: &Findings) -> bool {
    found.silent.is_empty() && found.disputes.is_empty() && found.cheaters.is_empty()
}

/// The tags for position r of the list, in the order of their senders.
fn tags_for(among: &[usize], messages: &Messages, r: usize) -> Vec<u8> {
    let mut tags = Vec::with_capacity(MARK * among.len());
    for s in 0..among.len() {
        if let (Some(message), true) = (&messages[among[s]], s != r) {
            let at = MARK * if r < s { r } else { r - 1 };
            tags.extend_from_slice(&message[at..at + MARK]);
        }
    }
    tags
}

fn summed(tags: &[u8]) -> Mark {
    let mut sum = [0; MARK];
    for k in 0..tags.len() / MARK {
        add(&mut sum, &tags[MARK * k..MARK * (k + 1)]);
    }
    sum
}

/// The findings on a last message that did not open. A tag that misses its hash is a dispute, and if none does the
/// sender has cheated.
fn misses(
    group: &Group,
    among: &[usize],
    r: usize,
    on: &Digest,
    tags: &[u8],
    hashes: &[u8],
    found: &mut Findings,
) {
    let (i, before) = (among[r], found.disputes.len());
    for k in 0..among.len() - 1 {
        let j = among[if k < r { k } else { k + 1 }];
        let hash = tag_hash(on, group.number(j), group.number(i), &tags[MARK * k..MARK * (k + 1)]);
        if hash[..] != hashes[HASH * k..HASH * (k + 1)] {
            found.disputes.push((group.point(i), group.point(j)));
        }
    }
    if found.disputes.len() == before {
        found.cheaters.push(group.point(i));
    }
}

/// Opens the messages of the places among, of which those in last get no reply. The set names those whom a complaint may
/// blame.
fn open(
    group: &Group,
    set: &[u8],
    among: &[usize],
    last: &[usize],
    label: &str,
    on: &Digest,
    messages: &Messages,
) -> Result<Opened, Stop> {
    let (head, long, mut least) = (MARK * (among.len() - 1), (MARK + HASH) * (among.len() - 1), Vec::new());
    for r in 0..among.len() {
        least.push(if has(last, among[r]) { long } else { head } + ZEROS);
    }
    let mut found = lacking(group, set, among, messages, &least);
    let mut out = Opened { messages: vec![None; group.size()], sums: vec![Vec::new(); group.size()] };
    let (mut hand, mut shut) = (vec![Vec::new(); group.size()], false);
    for r in 0..if is_empty(&found) { among.len() } else { 0 } {
        if let Some(message) = &messages[among[r]] {
            let (i, tags, mut body) =
                (among[r], tags_for(among, messages, r), message[least[r] - ZEROS..].to_vec());
            let sum = summed(&tags);
            stream(label, &sum, on, group.number(i), &mut body);
            if body[..ZEROS] == [0; ZEROS] {
                (out.messages[i], out.sums[i]) = (Some(body[ZEROS..].to_vec()), sum.to_vec());
            } else if has(last, i) {
                misses(group, among, r, on, &tags, &message[head..long], &mut found);
            } else {
                (hand[i], shut) = (tags, true);
            }
        }
    }
    if !is_empty(&found) {
        Err(Stop::Failed(Failure::Found(found)))
    } else if shut {
        Err(Stop::Hand(hand))
    } else {
        Ok(out)
    }
}

/// The findings from the answers of those who got their view tags. A complaint is a dispute, silence is silence, and
/// another answer names its sender.
pub fn handed(group: &Group, set: &[u8], hand: &[Vec<u8>], answers: &Messages) -> Findings {
    let (mut among, mut none) = (Vec::new(), Vec::new());
    for i in 0..hand.len() {
        if !hand[i].is_empty() {
            among.push(i);
            none.push(usize::MAX);
        }
    }
    lacking(group, set, &among, answers, &none)
}

/// The layer at the coordinator.
pub struct Chain {
    on: bool,
    /// The transcript hash of the parties.
    pub view: Digest,
    /// The number of the round that waits.
    pub round: usize,
}

impl Chain {
    /// The layer, on or off.
    pub fn new(on: bool) -> Self {
        Self { on, view: [0; 64], round: 1 }
    }

    /// Whether the layer is on.
    pub fn is_on(&self) -> bool {
        self.on
    }

    /// Whether the messages of the round that waits are sealed.
    pub fn encrypts(&self) -> bool {
        self.on && self.round >= 3
    }

    /// Opens them. The places in last get no reply.
    pub fn open(
        &self,
        group: &Group,
        set: &[u8],
        last: &[usize],
        messages: &Messages,
    ) -> Result<Opened, Stop> {
        open(group, set, &taggers(group, self.round), last, VIEW_STREAM, &self.view, messages)
    }

    /// Opens the disclosures after an early failure of a batch. They open only under the tags of all parties on it.
    pub fn open_failed(
        &self,
        group: &Group,
        session: &Digest,
        disclosures: &Messages,
    ) -> Result<Vec<Option<Vec<u8>>>, Findings> {
        if !self.on {
            return Ok(disclosures.to_vec());
        }
        let all = span(0, group.size());
        match open(group, &group.old, &all, &all, FAILED_STREAM, session, disclosures) {
            Ok(opened) => Ok(opened.messages),
            Err(Stop::Failed(Failure::Found(found))) => Err(found),
            Err(_) => Err(Findings::default()),
        }
    }

    /// The same as open in key generation and resharing, where nobody is identified.
    pub fn open_keying(&self, group: &Group, messages: &Messages) -> Result<Opened, Abort> {
        let last = if group.new > 0 && self.round == 6 { group.olds() } else { Vec::new() };
        match self.open(group, &[], &last, messages) {
            Ok(opened) => Ok(opened),
            Err(_) => Err(Abort::Missing),
        }
    }

    /// Adds the sums of tags and the hashes of all private parts to a reply, and moves the transcript hash on.
    pub fn wrap(&mut self, session: &Digest, opened: &Opened, mut reply: Reply) -> Reply {
        if !self.on {
            return reply;
        }
        let mut list = Vec::with_capacity(HASH * reply.private.len());
        for j in 0..reply.private.len() {
            if j < opened.sums.len() {
                reply.private[j].extend_from_slice(&opened.sums[j]);
            }
            list.extend_from_slice(&private_hash(&reply.private[j]));
        }
        for j in 0..reply.private.len() {
            reply.private[j].extend_from_slice(&list);
        }
        self.view = chained(if self.round == 1 { session } else { &self.view }, &reply.common, &list);
        self.round += 1;
        reply
    }
}

/// The coordinator's side of a batch.
pub struct Preparing<P = Either> {
    inner: coordinator::Preparing<P>,
    chain: Chain,
    ended: bool,
}

impl<P: Program> Preparing<P> {
    /// Starts a batch on an inner task, with the layer on or off, and gives the task for its parties.
    pub fn start(on: &Shared, task: Task, strings: [[u8; 64]; 2], sealed: bool) -> (Self, Vec<u8>) {
        let task = if sealed { sealed_task(task) } else { task };
        let (inner, bytes) = coordinator::Preparing::start_on(on, task, strings);
        (Self { inner, chain: Chain::new(sealed), ended: false }, bytes)
    }

    /// The parties whose messages the next call takes.
    pub fn group(&self) -> &Group {
        self.inner.group()
    }

    /// The follower's channel.
    pub fn channel(&self) -> &Channel {
        self.inner.channel()
    }

    /// The places that send their last message now: those that hold no output, at the commit point.
    fn leaving(&self) -> Vec<usize> {
        let (group, mut out) = (self.inner.group(), Vec::new());
        for i in 0..if self.inner.follower.is_early() { 0 } else { group.size() } {
            if !has(&group.holders, i) {
                out.push(i);
            }
        }
        out
    }

    /// Opens the further messages that the holders send after the last reply.
    pub fn open_last(&self, messages: &Messages) -> Result<Vec<Option<Vec<u8>>>, Findings> {
        if !self.chain.on {
            return Ok(messages.to_vec());
        }
        let group = self.inner.group();
        match self.chain.open(group, &self.inner.task.group.old, &group.olds(), messages) {
            Ok(opened) => Ok(opened.messages),
            Err(Stop::Failed(Failure::Found(found))) => Err(found),
            Err(_) => Err(Findings::default()),
        }
    }

    fn turn(&mut self, messages: &Messages) -> Result<Turn<Batch>, Stop> {
        let mut opened = Opened::default();
        let turn = if self.chain.encrypts() {
            opened =
                self.chain.open(self.inner.group(), &self.inner.task.group.old, &self.leaving(), messages)?;
            self.inner.round(&opened.messages)
        } else {
            self.inner.round(messages)
        };
        let session = self.inner.channel().session;
        match turn {
            Err(failure) => Err(Stop::Failed(failure)),
            Ok(Turn::Reply(reply)) => Ok(Turn::Reply(self.chain.wrap(&session, &opened, reply))),
            Ok(Turn::Done(mut batch, reply)) => {
                let reply = self.chain.wrap(&session, &opened, reply);
                if self.chain.on {
                    batch.ch.view = self.chain.view;
                }
                Ok(Turn::Done(batch, reply))
            }
        }
    }

    /// Takes the messages of a round. After a failure or the result, no round follows.
    pub fn round(&mut self, messages: &Messages) -> Result<Turn<Batch>, Stop> {
        if self.ended {
            return Err(Stop::Failed(Failure::Abort(Abort::OutOfTurn)));
        }
        let turn = self.turn(messages);
        self.ended = !matches!(turn, Ok(Turn::Reply(_)));
        turn
    }

    /// Whether the next round is the echo that commits.
    pub fn committing(&self) -> bool {
        !self.ended && self.inner.committing()
    }

    /// The findings from the disclosures. They open only under the tags of all parties on the failure.
    pub fn identify(self, disclosures: &Messages) -> Findings {
        match self.chain.open_failed(&self.inner.task.group, &self.inner.channel().session, disclosures) {
            Ok(shown) => self.inner.identify(&shown),
            Err(found) => found,
        }
    }
}

/// The follower of key generation with the layer on or off, and the task.
pub fn follow_keygen(committee: &Committee, sealed: bool) -> (keygen::KeyGen, Vec<u8>) {
    let mut follower = keygen::KeyGen::follow(committee);
    if sealed {
        follower.task = sealed_task(Task::keygen(committee));
    }
    let bytes = follower.task.write();
    (follower, bytes)
}

/// The coordinator's side of key generation or resharing.
pub struct Keying {
    inner: coordinator::Keying,
    group: Group,
    session: Digest,
    chain: Chain,
}

impl Keying {
    /// Starts key generation with the layer on or off, and gives the task.
    pub fn keygen(committee: &Committee, sealed: bool) -> (Self, Vec<u8>) {
        let (follower, bytes) = follow_keygen(committee, sealed);
        let group = follower.ch.group.clone();
        let inner = coordinator::Keying::KeyGen(Box::new(follower));
        (Self { inner, group, session: [0; 64], chain: Chain::new(sealed) }, bytes)
    }

    /// Starts resharing from this set to a new committee with the layer on or off, and gives the task.
    pub fn reshare(from: &Shared, set: &[u8], to: &Committee, sealed: bool) -> Option<(Self, Vec<u8>)> {
        let task = Task::reshare(from, set, to)?;
        let task = if sealed { sealed_task(task) } else { task };
        let inner = coordinator::Keying::Reshare(Box::new(reshare::Reshare::follow(&task, from, to)));
        Some((
            Self { inner, group: task.group.clone(), session: [0; 64], chain: Chain::new(sealed) },
            task.write(),
        ))
    }

    /// Takes the messages of a round. Nobody is identified in these sessions. The name of the new sharing is the
    /// parties' transcript hash before the last round.
    pub fn round(&mut self, messages: &Messages) -> Result<Turn<Shared>, Abort> {
        let mut opened = Opened::default();
        let turn = if self.chain.encrypts() {
            let inner = core::mem::replace(&mut self.inner, coordinator::Keying::Ended);
            opened = self.chain.open_keying(&self.group, messages)?;
            self.inner = inner;
            self.inner.round(&opened.messages)?
        } else {
            self.inner.round(messages)?
        };
        match &self.inner {
            coordinator::Keying::KeyGen(follower) => self.session = follower.ch.session,
            coordinator::Keying::Reshare(follower) => self.session = follower.ch.session,
            _ => {}
        }
        match turn {
            Turn::Reply(reply) => Ok(Turn::Reply(self.chain.wrap(&self.session, &opened, reply))),
            Turn::Done(mut shared, reply) => {
                if self.chain.on {
                    shared.name = self.chain.view;
                }
                Ok(Turn::Done(shared, self.chain.wrap(&self.session, &opened, reply)))
            }
        }
    }
}
