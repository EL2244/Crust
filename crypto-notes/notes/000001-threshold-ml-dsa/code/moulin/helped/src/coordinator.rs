//! The coordinator's further steps. The rounds of batches and of six-round phases are those of majority Moulin's coordinator.
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::hash::Digest;
use moulin_core::pack::{Vector, write_values};
use moulin_core::secret::Secret;
use moulin_majority::channel::Channel;
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::{self, Failure, Messages, Online, Turn, complaints, heard, take};
use moulin_majority::deal::Both;
use moulin_majority::group::{Group, has};
use moulin_majority::select::Findings;
use moulin_majority::sign::Batch;
use moulin_majority::wire::{Field, Reply, sum};
use moulin_majority::{Abort, Step, require};

use crate::committee::{named, ours, read_batch, signers};
use crate::deposit::{LONG, Ready, SHORT, field};
use crate::keygen::KeyGen;
use crate::reshare::Reshare;
use crate::short::Short;

/// The messages of the field's senders alone. Each place is written whole first, so that an empty one holds no old bytes.
fn senders(field: &Field, group: &Group, messages: &Messages) -> Vec<Option<Vec<u8>>> {
    let mut out = Vec::new();
    for j in 0..group.size() {
        out.push(Some(Vec::new()));
        if has(&field.from, j) {
            let (message, came) = heard(messages, j);
            if came {
                out[j] = Some(message);
            } else {
                out[j] = None;
            }
        }
    }
    out
}

/// The sums mod P and mod q over the senders of a round's one field.
fn sums(fields: &[Field], group: &Group, set: &[u8], messages: &Messages) -> Result<Both, Failure> {
    let field = &fields[0];
    let cuts = take(fields, group, set, &senders(field, group, messages))?;
    let (form, mut p, mut q, mut start) = (&field.entry[0], Vec::new(), Vec::new(), 0);
    for v in 0..form.len() {
        if form[v].modulus == Vector::values(0).modulus {
            p = sum::<Fp>(&cuts, &field.from, 0, start, form[v]);
        } else {
            q = sum::<Fq>(&cuts, &field.from, 0, start, form[v]);
        }
        start += form[v].len();
    }
    Ok((Secret::new(p), Secret::new(q)))
}

/// Takes the answers to the last reply of a batch on this task: the helpers' terms, and complaints of any holder.
pub(crate) fn collect(batch: Batch, task: &Task, messages: &Messages) -> Result<Ready, Failure> {
    let signers = &signers(task);
    let (field, group, set) = (field(&batch, signers), &batch.ch.group, &task.group.old);
    let (terms, disputes) = (sums(&[field], group, set, messages), complaints(group, set, messages).disputes);
    match terms {
        Ok(terms) if disputes.is_empty() => Ok(Ready::collected(batch, set, signers, named(task), terms)),
        Err(Failure::Found(mut found)) => {
            found.disputes = disputes;
            Err(Failure::Found(found))
        }
        _ => Err(Failure::Found(complaints(group, set, messages))),
    }
}

/// The coordinator's side of a batch with the layer off. It keeps the task, which names the signers.
pub struct Batching {
    rounds: coordinator::Preparing,
    task: Task,
}

/// A batch after its last reply, with the task on which it ran.
pub struct Prepared {
    pub(crate) batch: Batch,
    pub(crate) task: Task,
}

impl Batching {
    /// Starts a batch on a task that committee::batch gives for this sharing, and gives the task for its parties. It
    /// reads the task again from its bytes, as the parties do. The two strings must be uniform.
    pub fn start(on: &Shared, task: &Task, strings: [[u8; 64]; 2]) -> Option<(Self, Vec<u8>)> {
        let task = read_batch(&task.write(), on)?;
        let (rounds, bytes) = coordinator::Preparing::start_on(on, task.clone(), strings);
        Some((Self { rounds, task }, bytes))
    }

    /// The parties whose messages the next call takes.
    pub fn group(&self) -> &Group {
        self.rounds.group()
    }

    /// Takes the messages of a round, up to the last reply.
    pub fn round(&mut self, messages: &Messages) -> Result<Turn<Prepared>, Failure> {
        match self.rounds.round(messages)? {
            Turn::Reply(reply) => Ok(Turn::Reply(reply)),
            Turn::Done(batch, reply) => Ok(Turn::Done(Prepared { batch, task: self.task.clone() }, reply)),
        }
    }

    /// The findings from the disclosures.
    pub fn identify(self, disclosures: &Messages) -> Findings {
        self.rounds.identify(disclosures)
    }
}

impl Prepared {
    /// Takes the answers to the last reply.
    pub fn collect(self, messages: &Messages) -> Result<Ready, Failure> {
        collect(self.batch, &self.task, messages)
    }
}

impl Ready {
    /// At the coordinator: the complaints among the answers to the last reply of a phase, on the set of the batch's task.
    pub fn complaints(&self, messages: &Messages) -> Findings {
        complaints(&self.batch.ch.group, &self.set, messages)
    }
}

/// Starts a six-round phase on these attempts, and gives the request for the holders. Its rounds read Ready::batch.
pub fn long(
    ready: &mut Ready,
    set: &[u8],
    numbers: &[u8],
    message: &[u8],
) -> Result<(Online, Vec<u8>), Abort> {
    require(ready.led(set), Abort::Task)?;
    let request = ready.batch.request(numbers, message, &[LONG]);
    Ok((Online::on(ready.signing(&request, message)?.0, set), request))
}

/// Starts a six-round phase on the key file of the batch's sharing, and gives the request for the holders.
pub fn long_key_file(
    ready: &mut Ready,
    set: &[u8],
    numbers: &[u8],
    on: &Shared,
    old: &[u8],
) -> Result<(Online, Vec<u8>), Abort> {
    require(ready.led(set), Abort::Task)?;
    let follower = ready.filed_long(numbers, on, old)?.0;
    Ok((Online::on(follower, set), ready.file_request(numbers, on, old, LONG)))
}

/// The coordinator's side of a four-round phase.
pub struct FourRounds {
    pub(crate) follower: Short,
    set: Vec<u8>,
    ended: bool,
}

fn add<F: Scalar>(sums: &mut [F], own: &[F]) {
    for k in 0..sums.len() {
        sums[k] = sums[k] + own[k];
    }
}

impl FourRounds {
    /// Starts a four-round phase on these attempts, and gives the request for the signers.
    pub fn start(
        ready: &mut Ready,
        set: &[u8],
        numbers: &[u8],
        message: &[u8],
    ) -> Result<(Self, Vec<u8>), Abort> {
        require(ready.led(set), Abort::Task)?;
        let request = ready.batch.request(numbers, message, &[SHORT]);
        Ok((Self { follower: ready.opening(&request, message)?.0, set: set.to_vec(), ended: false }, request))
    }

    /// Takes the messages of a round, by place among the holders, and adds the own share to their sums. The phase ends
    /// with the signatures that verify, which may be none.
    pub fn round(&mut self, ready: &Ready, messages: &Messages) -> Result<Turn<Vec<Vec<u8>>>, Failure> {
        if self.ended || !self.follower.belongs(ready) {
            return Err(Failure::Abort(Abort::OutOfTurn));
        }
        let turn = self.turn(ready, messages);
        self.ended = !matches!(turn, Ok(Turn::Reply(_)));
        turn
    }

    /// Starts a four-round phase on the key file of the batch's sharing, and gives the request for the signers.
    pub fn key_file(
        ready: &mut Ready,
        set: &[u8],
        numbers: &[u8],
        on: &Shared,
        old: &[u8],
    ) -> Result<(Self, Vec<u8>), Abort> {
        require(ready.led(set), Abort::Task)?;
        let follower = ready.sign_key_file(numbers, on, old)?.0;
        Ok((Self { follower, set: set.to_vec(), ended: false }, ready.file_request(numbers, on, old, SHORT)))
    }

    fn turn(&mut self, ready: &Ready, messages: &Messages) -> Result<Turn<Vec<Vec<u8>>>, Failure> {
        let ch = &self.follower.ch;
        let (mut p, mut q) = sums(ch.fields(), &ch.group, &self.set, messages)?;
        add(&mut p, &self.follower.last.0);
        add(&mut q, &self.follower.last.1);
        if ch.round == 4 {
            return Ok(Turn::Done(self.follower.signatures(ready, &p), Reply::default()));
        }
        let mut out = Reply { common: write_values(&p), private: vec![Vec::new(); ch.group.size()] };
        out.common.extend_from_slice(&write_values(&q));
        match self.follower.step(ready, &out.shared()) {
            Err(abort) => Err(Failure::Abort(abort)),
            Ok(_) => {
                Ok(if self.follower.live() == 0 { Turn::Done(Vec::new(), out) } else { Turn::Reply(out) })
            }
        }
    }
}

/// The rule for the kind of phase. It counts four-round attempts since the last signature, in all and for each message,
/// and turns to six rounds at a limit. The caller names each message by a digest. No security claim depends on it.
pub struct Fallback {
    limit: usize,
    since: usize,
    messages: Vec<Digest>,
    counts: Vec<usize>,
}

impl Fallback {
    /// The rule with this limit. A group whose helpers leave takes usize::MAX.
    pub fn new(limit: usize) -> Self {
        Self { limit, since: 0, messages: Vec::new(), counts: Vec::new() }
    }

    /// The place of a message's count, or the number of counts.
    fn place(&self, message: &Digest) -> usize {
        let mut place = self.messages.len();
        for i in 0..self.messages.len() {
            if self.messages[i] == *message {
                place = i;
            }
        }
        place
    }

    /// How many of the offered attempts the next phase takes, and its kind. linked tells that all holders are reachable.
    pub fn next(&mut self, message: &Digest, offered: usize, linked: bool) -> (usize, u8) {
        let place = self.place(message);
        if place == self.messages.len() {
            self.messages.push(*message);
            self.counts.push(0);
        }
        let count = if self.since > self.counts[place] { self.since } else { self.counts[place] };
        if count >= self.limit && linked {
            return (offered, LONG);
        }
        let taken =
            if count < self.limit && self.limit - count < offered { self.limit - count } else { offered };
        self.since += taken;
        self.counts[place] += taken;
        (taken, SHORT)
    }

    /// Takes a signature on this message, whose count goes.
    pub fn signed(&mut self, message: &Digest) {
        let place = self.place(message);
        self.since = 0;
        if place < self.messages.len() {
            let last = self.messages.len() - 1;
            (self.messages[place], self.counts[place]) = (self.messages[last], self.counts[last]);
            self.messages.truncate(last);
            self.counts.truncate(last);
        }
    }
}

pub(crate) enum Follower {
    KeyGen(Box<KeyGen>),
    Reshare(Box<Reshare>),
}

/// The coordinator's side of key generation or resharing. It ends with the public part of the new sharing.
pub struct Keying {
    follower: Follower,
    made: Option<Box<Shared>>,
    ended: bool,
}

impl Keying {
    /// Starts key generation on a committee of this protocol, and gives the task.
    pub fn keygen(committee: &Committee) -> Option<(Self, Vec<u8>)> {
        if !ours(committee) {
            return None;
        }
        let follower = Follower::KeyGen(Box::new(KeyGen::follow(committee)));
        Some((Self { follower, made: None, ended: false }, Task::keygen(committee).write()))
    }

    /// Starts resharing from this set to a new committee, and gives the task.
    pub fn reshare(from: &Shared, set: &[u8], to: &Committee) -> Option<(Self, Vec<u8>)> {
        if !ours(&from.committee) || !ours(to) {
            return None;
        }
        let task = Task::reshare(from, set, to)?;
        let follower = Follower::Reshare(Box::new(Reshare::follow(&task, from, to)));
        Some((Self { follower, made: None, ended: false }, task.write()))
    }

    /// The coordinator on this follower.
    pub(crate) fn on(follower: Follower) -> Self {
        Self { follower, made: None, ended: false }
    }

    pub(crate) fn channel(&self) -> &Channel {
        match &self.follower {
            Follower::KeyGen(follower) => follower.channel(),
            Follower::Reshare(follower) => follower.channel(),
        }
    }

    /// The follower's step, which ends with the share of no party.
    fn follow(&mut self, common: &[u8]) -> Result<Option<Share>, Abort> {
        match &mut self.follower {
            Follower::KeyGen(follower) => match follower.round(common, &[0; 64])? {
                Step::Done(share, _) => Ok(Some(share)),
                Step::Send(_) => Ok(None),
            },
            Follower::Reshare(follower) => match follower.round(common)? {
                Step::Done(share, _) => Ok(share),
                Step::Send(_) => Ok(None),
            },
        }
    }

    /// Takes the messages of a round. Nobody is identified in these sessions.
    pub fn round(&mut self, messages: &Messages) -> Result<Turn<Shared>, Abort> {
        require(!self.ended, Abort::OutOfTurn)?;
        self.ended = true;
        let out = coordinator::Keying::relay(self.channel(), messages)?;
        if let Some(shared) = self.made.take() {
            return Ok(Turn::Done(*shared, out));
        }
        if let Some(share) = self.follow(&out.shared())? {
            self.made = Some(Box::new(share.public));
        }
        self.ended = false;
        Ok(Turn::Reply(out))
    }
}
