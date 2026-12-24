//! The coordinator. It forms replies, follows the public steps, and makes each public test before its reply leaves. The
//! parties do not trust it. If it is honest, a failed batch or online phase leaves it findings on who cheated.
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::LEN_L;
use moulin_core::hash::{Digest, hash_long};
use moulin_core::pack::{Vector, read_into, write_values};
use moulin_core::shamir::Fit;
use zeroize::Zeroize;

use crate::channel::Channel;
use crate::committee::{Committee, Shared, Task};
use crate::decode::{Column, Misfit, lists};
use crate::group::{Group, has};
use crate::keygen::KeyGen;
use crate::packed::Desk;
use crate::prepare::{Either, Prepare, Program};
use crate::reshare::Reshare;
use crate::rounding::candidates;
use crate::select::Findings;
use crate::sign::{Batch, Signing, image};
use crate::suite::MESSAGE;
use crate::wire::{Cut, Field, Reply, Route, reply, sum};
use crate::{Abort, Step, require};

/// What the parties sent in a round, by place. None stands for silence.
pub type Messages = [Option<Vec<u8>>];

/// The coordinator's move after a round.
pub enum Turn<T> {
    /// A reply, to which the parties answer.
    Reply(Reply),
    /// The result, with a last reply that only a complaint answers. It has no private parts if nobody waits for it.
    Done(T, Reply),
}

/// Why a session ended early.
pub enum Failure {
    /// Messages were missing, malformed or inconsistent, or a party complained.
    Found(Findings),
    /// A test failed before the commit point. The coordinator asks all parties to disclose, and calls identify.
    Disclose,
    /// A call came out of turn, or the follower failed a test that leaves no finding.
    Abort(Abort),
}

/// Notes a complaint of the party at place j, which is one byte that names another party of the set.
fn complaint(set: &[u8], own: u8, message: &[u8], found: &mut Findings) -> bool {
    let blames = blames(set, own, message);
    if blames {
        found.disputes.push((own, message[0]));
    }
    blames
}

/// Whether a message is such a complaint.
pub fn blames(set: &[u8], own: u8, message: &[u8]) -> bool {
    message.len() == 1 && message[0] != own && lists(set, message[0])
}

/// The message of place j, and whether it came.
pub fn heard(messages: &Messages, j: usize) -> (Vec<u8>, bool) {
    if j >= messages.len() {
        return (Vec::new(), false);
    }
    match &messages[j] {
        Some(message) => (message.clone(), true),
        None => (Vec::new(), false),
    }
}

/// The complaints among the answers to a last reply.
pub fn complaints(group: &Group, set: &[u8], messages: &Messages) -> Findings {
    let mut found = Findings::default();
    for j in 0..group.size() {
        complaint(set, group.point(j), &heard(messages, j).0, &mut found);
    }
    found
}

/// The messages cut by fields. A missing message is silence, a complaint is a dispute, and a false form names its
/// sender. Without a set, as in resharing, only the senders of a field owe a message.
pub fn take(fields: &[Field], group: &Group, set: &[u8], messages: &Messages) -> Result<Vec<Cut>, Failure> {
    let (mut found, mut cuts) = (Findings::default(), Vec::new());
    for j in 0..group.size() {
        let ((message, came), mut sends) = (heard(messages, j), !set.is_empty());
        for n in 0..fields.len() {
            sends = sends || has(&fields[n].from, j);
        }
        if sends && !came {
            found.silent.push(group.point(j));
        } else if !complaint(set, group.point(j), &message, &mut found) {
            match Cut::message(fields, j, &message) {
                Some(cut) => cuts.push(cut),
                None => found.cheaters.push(group.point(j)),
            }
        }
    }
    if cuts.len() == group.size() { Ok(cuts) } else { Err(Failure::Found(found)) }
}

/// The points in the first field, one row for each party.
fn rows<F: Scalar>(cuts: &[Cut]) -> Vec<F> {
    let mut rows = Vec::new();
    for j in 0..cuts.len() {
        read_into(cuts[j].at(0), &mut rows);
    }
    rows
}

/// All points of value k.
pub fn column<F: Scalar>(rows: &[F], parties: usize, k: usize) -> Vec<F> {
    let mut column = Vec::with_capacity(parties);
    for j in 0..parties {
        column.push(rows[rows.len() / parties * j + k]);
    }
    column
}

/// The tests after the commit point. Listed symbols must be those of the vector that the round before spread, which due
/// holds, and all points must fit degree f. It gives the bytes of the values at 0.
fn consistent(field: &Field, group: &Group, cuts: &[Cut], due: &mut Vec<u8>) -> Result<Vec<u8>, Failure> {
    let (mut found, row, fit) = (Findings::default(), due.len() / cuts.len(), group.f);
    for j in 0..if due.is_empty() { 0 } else { cuts.len() } {
        if *cuts[j].at(0) != due[row * j..row * (j + 1)] {
            found.cheaters.push(group.point(j));
        }
    }
    if !found.cheaters.is_empty() {
        return Err(Failure::Found(found));
    }
    let (mut values, mut misfit) = (Vec::new(), Vec::new());
    if !field.entry[0].is_empty() && field.entry[0][0].modulus == Fp::MODULUS {
        let rows = rows::<Fp>(cuts);
        match Fit::at_zero(&group.old, fit).open(&rows) {
            Some(opened) => values = write_values(&opened),
            None => {
                for k in 0..rows.len() / cuts.len() {
                    misfit.push(Column::P(column(&rows, cuts.len(), k)));
                }
            }
        }
    } else if !field.entry[0].is_empty() {
        let rows = rows::<Fq>(cuts);
        match Fit::at_zero(&group.old, fit).open(&rows) {
            Some(opened) => values = write_values(&opened),
            None => {
                for k in 0..rows.len() / cuts.len() {
                    misfit.push(Column::Q(column(&rows, cuts.len(), k)));
                }
            }
        }
    }
    if !misfit.is_empty() {
        found.misfit = Some(Misfit { parties: group.old.clone(), degree: fit, values: misfit });
        return Err(Failure::Found(found));
    }
    *due = if field.route == Route::Spread { field.spread(group, &values).to_vec() } else { Vec::new() };
    Ok(values)
}

/// Whether the points in a field fit, if it is a spread.
fn spread_fits(field: &Field, group: &Group, cuts: &[Cut]) -> bool {
    if field.route == Route::Spread { consistent(field, group, cuts, &mut Vec::new()).is_ok() } else { true }
}

/// The digest of a message without its tags, by which a replay is compared.
pub fn digest(cut: &Cut, fields: usize) -> Digest {
    let mut entries = Vec::new();
    for n in 0..fields {
        entries.extend_from_slice(cut.at(2 * n));
    }
    hash_long(MESSAGE, &entries)
}

/// The coordinator's side of a batch.
pub struct Preparing<P = Either> {
    pub(crate) task: Task,
    pub(crate) on: Shared,
    pub(crate) follower: Prepare<P>,
    /// The strings are secret until they are sent. They lie in a box, so that a move leaves no copy behind.
    strings: Box<[[u8; 64]; 2]>,
    /// The nonces, the commitments to seeds and to session keys, the digests of all early messages, and the early replies.
    pub(crate) nonces: Vec<Vec<u8>>,
    pub(crate) seeds: Vec<Vec<u8>>,
    pub(crate) commitments: Vec<Vec<u8>>,
    pub(crate) digests: Vec<Vec<Digest>>,
    pub(crate) replies: Vec<Reply>,
    /// The sum of the rounding field: each rounded candidate less its mask mod q.
    rounded: Vec<Fq>,
    desk: Desk,
    due: Vec<u8>,
    ended: bool,
}

impl<P> Drop for Preparing<P> {
    fn drop(&mut self) {
        self.strings.zeroize();
    }
}

impl Preparing {
    /// Starts a batch of the shape that Task::batch takes, and gives the task for its parties. The two strings must be
    /// uniform.
    pub fn start(
        on: &Shared,
        set: &[u8],
        [attempts, k, w]: [usize; 3],
        strings: [[u8; 64]; 2],
    ) -> Option<(Self, Vec<u8>)> {
        Some(Self::start_on(on, Task::batch(on, set, attempts, k, w)?, strings))
    }
}

impl<P: Program> Preparing<P> {
    /// The same for any program, on a task that the caller has formed.
    pub fn start_on(on: &Shared, task: Task, strings: [[u8; 64]; 2]) -> (Self, Vec<u8>) {
        let (follower, bytes, desk) = (Prepare::follow(&task, &on.key), task.write(), Desk::new(&task));
        let (commitments, digests, replies) = (Vec::new(), Vec::new(), Vec::new());
        (
            Self {
                task,
                on: on.clone(),
                follower,
                strings: Box::new(strings),
                nonces: Vec::new(),
                seeds: Vec::new(),
                commitments,
                digests,
                replies,
                rounded: Vec::new(),
                desk,
                due: Vec::new(),
                ended: false,
            },
            bytes,
        )
    }

    /// The follower's channel.
    pub fn channel(&self) -> &Channel {
        &self.follower.early().ch
    }

    /// The parties whose messages the next call takes.
    pub fn group(&self) -> &Group {
        &self.follower.early().ch.group
    }

    /// The rounded values of the candidate that serves attempt i.
    fn live(&self, i: usize) -> &[Fq] {
        let c = self.follower.early().audit.live[i];
        &self.rounded[COORDINATES * c..COORDINATES * (c + 1)]
    }

    /// The images under A of the parts of the nonces that the coordinator alone knows.
    fn images(&self) -> Vec<u8> {
        let mut images = Vec::new();
        for i in 0..self.task.attempts {
            images.extend_from_slice(&image(&self.on.key, &self.desk.plus_nonce(i, self.live(i))));
        }
        write_values(&images)
    }

    /// The reply to an early round, with the audit.
    fn early(&mut self, fields: &[Field], cuts: Vec<Cut>) -> Result<Reply, Failure> {
        let (group, round, mut digests) = (&self.task.group, self.digests.len() + 1, Vec::new());
        for j in 0..cuts.len() {
            digests.push(digest(&cuts[j], fields.len()));
            if round == 1 {
                self.nonces.push(cuts[j].at(0).to_vec());
                if !self.task.sealed {
                    self.seeds.push(cuts[j].at(2).to_vec());
                }
            } else if round == 2 {
                self.commitments.push(cuts[j].at(2 * (fields.len() - 2)).to_vec());
                if self.task.sealed {
                    self.seeds.push(cuts[j].at(2 * (fields.len() - 3)).to_vec());
                }
            }
        }
        self.digests.push(digests);
        let e = self.follower.early();
        if round == 3 {
            self.rounded =
                sum(&cuts, &group.rounders(), 4, 0, Vector::values_q(COORDINATES * candidates(&self.task)));
        } else if round == 4 {
            let mut found = Findings::default();
            found.cheaters = group.points(&e.audit.false_seeds(group, &self.nonces, &self.seeds, &cuts));
            if !found.cheaters.is_empty() {
                return Err(Failure::Found(found));
            } else if !e.audit.passes(group, &e.dithers, &self.rounded, &cuts) {
                return Err(Failure::Disclose);
            }
        }
        let Some((clear, given)) = self.desk.give(e, round, &cuts) else { return Err(Failure::Disclose) };
        let strings: &[[u8; 64]; 2] = &self.strings;
        let word = if round == 2 || round == 3 {
            ct::open(strings[round - 2]).to_vec()
        } else if round == if group.k == 0 { 4 } else { 7 } {
            self.images()
        } else {
            clear
        };
        Ok(reply(fields, group, &cuts, &[word], &given))
    }

    /// Whether the next round is the echo that commits.
    pub fn committing(&self) -> bool {
        !self.ended && self.follower.at_commit()
    }

    /// Takes the messages of a round. After a failure or the result, no round follows.
    pub fn round(&mut self, messages: &Messages) -> Result<Turn<Batch>, Failure> {
        if self.ended {
            return Err(Failure::Abort(Abort::OutOfTurn));
        }
        let turn = self.turn(messages);
        self.ended = !matches!(turn, Ok(Turn::Reply(_)));
        turn
    }

    fn turn(&mut self, messages: &Messages) -> Result<Turn<Batch>, Failure> {
        let (fields, group, early) =
            (self.follower.early().ch.fields().to_vec(), self.group().clone(), self.follower.is_early());
        let cuts = take(&fields, &group, &self.task.group.old, messages)?;
        let out = if early {
            self.early(&fields, cuts)?
        } else {
            consistent(&fields[0], &group, &cuts, &mut self.due)?;
            reply(&fields, &group, &cuts, &[], &[])
        };
        match self.follower.round(&out.shared()) {
            Err(abort) => Err(if early { Failure::Disclose } else { Failure::Abort(abort) }),
            Ok(Step::Done(Some(mut batch), _)) => {
                for i in 0..batch.attempts.len() {
                    if let Some(attempt) = &mut batch.attempts[i] {
                        let known = self.desk.plus_nonce(i, self.live(i));
                        for k in 0..LEN_L {
                            attempt.public[k] = attempt.public[k] + known[k];
                        }
                    }
                }
                Ok(Turn::Done(batch, out))
            }
            Ok(_) => {
                if self.follower.is_early() {
                    self.replies.push(out.clone());
                } else {
                    self.replies = Vec::new();
                }
                Ok(Turn::Reply(out))
            }
        }
    }
}

/// The coordinator's side of an online phase.
pub struct Online {
    follower: Signing,
    set: Vec<u8>,
    due: Vec<u8>,
    ended: bool,
}

impl Online {
    /// Spends these attempts of the coordinator's batch on the message M', and gives the request for the holders. The
    /// set is that of the batch's task, whose parties a complaint may name.
    pub fn start(
        batch: &mut Batch,
        set: &[u8],
        numbers: &[u8],
        message: &[u8],
    ) -> Result<(Self, Vec<u8>), Abort> {
        let request = batch.request(numbers, message, &[]);
        Ok((Self::on(batch.sign(&request, message)?.0, set), request))
    }

    /// The same on a follower that has started.
    pub fn on(follower: Signing, set: &[u8]) -> Self {
        Self { follower, set: set.to_vec(), due: Vec::new(), ended: false }
    }

    /// The follower's channel.
    pub fn channel(&self) -> &Channel {
        &self.follower.ch
    }

    /// The attempts that are still in the phase. After round 5 these are the accepted ones.
    pub fn live(&self) -> usize {
        self.follower.live()
    }

    /// Takes the messages of a round. The phase ends with the signatures that verify, which may be none.
    pub fn round(&mut self, batch: &Batch, messages: &Messages) -> Result<Turn<Vec<Vec<u8>>>, Failure> {
        if self.ended || !self.follower.belongs(batch) {
            return Err(Failure::Abort(Abort::OutOfTurn));
        }
        let turn = self.turn(batch, messages);
        self.ended = !matches!(turn, Ok(Turn::Reply(_)));
        turn
    }

    fn turn(&mut self, batch: &Batch, messages: &Messages) -> Result<Turn<Vec<Vec<u8>>>, Failure> {
        let (fields, group) = (self.follower.ch.fields().to_vec(), &self.follower.ch.group.clone());
        let cuts = take(&fields, group, &self.set, messages)?;
        let values = consistent(&fields[0], group, &cuts, &mut self.due)?;
        if fields[0].route == Route::Tell {
            self.follower.ch.close();
            return Ok(Turn::Done(
                self.follower.signatures(batch, &moulin_core::pack::read_values(&values)),
                Reply::default(),
            ));
        }
        let out = reply(&fields, group, &cuts, &[], &[]);
        match self.follower.round(batch, &out.shared()) {
            Err(abort) => Err(Failure::Abort(abort)),
            Ok(_) => Ok(if self.live() == 0 { Turn::Done(Vec::new(), out) } else { Turn::Reply(out) }),
        }
    }
}

/// The coordinator's side of key generation or resharing. It ends with the public part of the new sharing.
pub enum Keying {
    /// Key generation. The parts lie in boxes, so that a stage leaves few bytes unused.
    KeyGen(Box<KeyGen>),
    /// Resharing.
    Reshare(Box<Reshare>),
    /// The round in which the parties say that they stored their shares.
    Stored(Box<Shared>, Box<Channel>),
    /// After the result or a failure.
    Ended,
}

impl Keying {
    /// Starts key generation, and gives the task.
    pub fn keygen(committee: &Committee) -> (Self, Vec<u8>) {
        (Self::KeyGen(Box::new(KeyGen::follow(committee))), Task::keygen(committee).write())
    }

    /// Starts resharing from this set to a new committee, and gives the task.
    pub fn reshare(from: &Shared, set: &[u8], to: &Committee) -> Option<(Self, Vec<u8>)> {
        let task = Task::reshare(from, set, to)?;
        Some((Self::Reshare(Box::new(Reshare::follow(&task, from, to))), task.write()))
    }

    /// The reply to the messages on a follower's channel. The points of a spread vector must fit.
    pub fn relay(ch: &Channel, messages: &Messages) -> Result<Reply, Abort> {
        let (fields, group) = (ch.fields(), &ch.group);
        let Ok(cuts) = take(fields, group, &[], messages) else { return Err(Abort::Missing) };
        require(spread_fits(&fields[0], group, &cuts), Abort::Inconsistent)?;
        Ok(reply(fields, group, &cuts, &[], &[]))
    }

    fn turn(self, messages: &Messages) -> Result<(Self, Turn<Shared>), Abort> {
        match self {
            Self::KeyGen(mut follower) => {
                let out = Self::relay(&follower.ch, messages)?;
                match follower.round(&out.shared(), &[0; 64])? {
                    Step::Done(share, _) => {
                        Ok((Self::Stored(Box::new(share.public), Box::new(follower.ch)), Turn::Reply(out)))
                    }
                    Step::Send(_) => Ok((Self::KeyGen(follower), Turn::Reply(out))),
                }
            }
            Self::Reshare(mut follower) => {
                let out = Self::relay(&follower.ch, messages)?;
                match follower.round(&out.shared())? {
                    Step::Done(Some(share), _) => {
                        Ok((Self::Stored(Box::new(share.public), Box::new(follower.ch)), Turn::Reply(out)))
                    }
                    _ => Ok((Self::Reshare(follower), Turn::Reply(out))),
                }
            }
            Self::Stored(shared, ch) => Ok((Self::Ended, Turn::Done(*shared, Self::relay(&ch, messages)?))),
            Self::Ended => Err(Abort::OutOfTurn),
        }
    }

    /// Takes the messages of a round. Nobody is identified in these sessions.
    pub fn round(&mut self, messages: &Messages) -> Result<Turn<Shared>, Abort> {
        let (next, turn) = core::mem::replace(self, Self::Ended).turn(messages)?;
        *self = next;
        Ok(turn)
    }
}
