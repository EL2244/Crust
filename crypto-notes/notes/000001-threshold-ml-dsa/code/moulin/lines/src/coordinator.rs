//! The coordinator's side of a batch of lines, plain or packed. It takes the steps of majority Moulin's coordinator: it forms
//! replies, follows the public steps, and after an early failure replays each party on what it disclosed. Beside these
//! it names the sender of a false piece at once and forms the replies of a packed batch.
//! The module sealed wraps it.
#![allow(clippy::result_large_err, clippy::field_reassign_with_default)]
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::hash::Digest;
use moulin_core::pack::{Vector, read_into, write_values};
use moulin_core::shamir::Fit;
use moulin_majority::channel::{COMMITMENT, Channel, key_commitments};
use moulin_majority::committee::{KEY, Shared, Task};
use moulin_majority::coordinator::{
    Failure, Messages, Turn, blames, column, complaints, digest, heard, take,
};
use moulin_majority::decode::{Column, Misfit};
use moulin_majority::group::{Group, has, position};
use moulin_majority::prepare::{Prepare, Program};
use moulin_majority::rounding::{candidates, seed_commitment};
use moulin_majority::select::Findings;
use moulin_majority::sign::{Batch, image};
use moulin_majority::wire::{Cut, Field, Reply, Route, reply, sum};
use moulin_majority::{Abort, Step};
use zeroize::Zeroize;

use crate::batch::PIECE_FIELD;
use crate::hash::bind;
use crate::packed::desk::Desk;
use crate::packed::layout::Layout;
use crate::suite::Suite;
use crate::{batch, packed};

/// The points in the first field, one row for each party.
fn rows<F: Scalar>(cuts: &[Cut]) -> Vec<F> {
    let mut rows = Vec::new();
    for j in 0..cuts.len() {
        read_into(cuts[j].at(0), &mut rows);
    }
    rows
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

/// The coordinator's side of a batch.
pub struct Preparing<P> {
    pub(crate) task: Task,
    on: Shared,
    pub(crate) follower: Prepare<P>,
    /// The strings are secret until they are sent. They lie in a box, so that a move leaves no copy behind.
    strings: Box<[[u8; 64]; 2]>,
    /// The nonces, the commitments to seeds and to session keys, the digests of all early messages, and the early replies.
    nonces: Vec<Vec<u8>>,
    seeds: Vec<Vec<u8>>,
    commitments: Vec<Vec<u8>>,
    digests: Vec<Vec<Digest>>,
    replies: Vec<Reply>,
    /// The sum of the rounding field: each rounded candidate less its mask mod q.
    rounded: Vec<Fq>,
    /// The binding hash of each place's piece, if it gives one.
    binds: Vec<Vec<u8>>,
    /// What a packed batch adds.
    desk: Option<Box<Desk>>,
    due: Vec<u8>,
    ended: bool,
}

impl<P> Drop for Preparing<P> {
    fn drop(&mut self) {
        self.strings.zeroize();
    }
}

impl<P: Program> Preparing<P> {
    /// Starts a batch on a task of this suite, and gives the task's bytes. The two strings must be uniform.
    pub fn start(on: &Shared, task: Task, suite: &Suite, strings: [[u8; 64]; 2]) -> (Self, Vec<u8>) {
        let (follower, bytes) = (Prepare::follow(&task, &on.key), task.write());
        let desk = if task.group.k == 0 {
            None
        } else {
            Some(Box::new(Desk::new(Layout::of(&task, &suite.profile))))
        };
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
                binds: Vec::new(),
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
            images.extend_from_slice(&image(&self.on.key, self.live(i)));
        }
        write_values(&images)
    }

    /// The parties whose audited seeds or pieces miss their hashes.
    fn false_lists(&self, cuts: &[Cut]) -> Vec<u8> {
        let (e, group, mut named) = (self.follower.early(), &self.task.group, Vec::new());
        let (rounders, seeds) =
            (group.rounders(), e.audit.false_seeds(group, &self.nonces, &self.seeds, cuts));
        for d in 0..rounders.len() {
            let i = rounders[d];
            let hash = bind(&e.ch.session, group.number(i), cuts[i].at(2 * PIECE_FIELD));
            if has(&seeds, i) || hash != self.binds[i] {
                named.push(group.point(i));
            }
        }
        named
    }

    /// The reply to an early round, with the audit.
    fn early(&mut self, fields: &[Field], cuts: Vec<Cut>) -> Result<Reply, Failure> {
        let (group, round, mut digests) = (&self.task.group, self.digests.len() + 1, Vec::new());
        let bound = if group.k == 0 { batch::BIND_FIELD } else { packed::BIND_FIELD };
        for j in 0..cuts.len() {
            digests.push(digest(&cuts[j], fields.len()));
            if round == 1 {
                self.nonces.push(cuts[j].at(0).to_vec());
            } else if round == 2 {
                self.commitments.push(cuts[j].at(2 * (fields.len() - 2)).to_vec());
                self.binds.push(cuts[j].at(2 * bound).to_vec());
            }
            // The commitments to seeds come in round 1, and under the sealed layer in round 2.
            if round == 1 + self.task.sealed as usize {
                self.seeds.push(cuts[j].at(if round == 1 { 2 } else { 2 * (fields.len() - 3) }).to_vec());
            }
        }
        self.digests.push(digests);
        let e = self.follower.early();
        if round == 3 {
            self.rounded =
                sum(&cuts, &group.rounders(), 4, 0, Vector::values_q(COORDINATES * candidates(&self.task)));
        } else if round == 4 {
            let mut found = Findings::default();
            found.cheaters = self.false_lists(&cuts);
            if !found.cheaters.is_empty() {
                return Err(Failure::Found(found));
            } else if !e.audit.passes(group, &e.dithers, &self.rounded, &cuts) {
                return Err(Failure::Disclose);
            }
        }
        let (mut words, mut given) = (Vec::new(), Vec::new());
        if let Some(desk) = &mut self.desk {
            let Some((clear, points)) = desk.give(e, round, &cuts) else { return Err(Failure::Disclose) };
            given = points;
            if round != 2 && round != 4 {
                words.push(clear);
            }
        }
        let strings: &[[u8; 64]; 2] = &self.strings;
        if round == 2 || round == 3 {
            words.push(ct::open(strings[round - 2]).to_vec());
        } else if round == 4 {
            words.push(self.images());
        }
        Ok(reply(fields, group, &cuts, &words, &given))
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
                        let known = self.live(i);
                        for k in 0..attempt.public.len() {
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

    /// The bytes of seeds in the disclosure of place i.
    fn seed_bytes(&self, i: usize) -> usize {
        if has(&self.task.group.rounders(), i) { KEY * candidates(&self.task) } else { 0 }
    }

    /// Whether the disclosed seeds of place i meet their commitments.
    fn seeds_hold(&self, i: usize, seeds: &[u8]) -> bool {
        let (number, mut bound) = (self.task.group.number(i), true);
        for c in 0..seeds.len() / KEY {
            let due = &self.seeds[i][COMMITMENT * c..COMMITMENT * (c + 1)];
            bound = bound
                && seed_commitment(&seeds[KEY * c..KEY * (c + 1)], &self.nonces[i], number, c)[..] == *due;
        }
        bound
    }

    /// Whether the disclosed seeds and keys of place i meet their commitments.
    fn bound(&self, i: usize, shown: &[u8]) -> bool {
        let (group, (seeds, keys)) = (&self.task.group, shown.split_at(self.seed_bytes(i)));
        key_commitments(group, &self.channel().session, i, keys) == self.commitments[i]
            && self.seeds_hold(i, seeds)
    }

    /// The session key that place i disclosed for its partner j.
    fn key<'a>(&self, shown: &'a [u8], i: usize, j: usize) -> &'a [u8] {
        let at = self.seed_bytes(i) + KEY * position(&self.task.group.partners(i), j);
        &shown[at..at + KEY]
    }

    /// Whether the replayed party gives the message that it sent after reply number n.
    fn repeats(&self, party: &mut Prepare<P>, i: usize, n: usize) -> bool {
        let Ok(Step::Send(message)) = party.round(&self.replies[n].to(i)) else { return false };
        let fields = party.early().ch.fields();
        match Cut::message(fields, i, &message) {
            Some(cut) => digest(&cut, fields.len()) == self.digests[n + 1][i],
            None => false,
        }
    }

    /// The parties that differ from their replay in the first round in which any differs. They run one at a time, since
    /// each holds as much as a live party.
    fn replay(&self, shown: &[Vec<u8>]) -> Vec<u8> {
        let (mut named, mut first) = (Vec::new(), self.replies.len());
        for i in 0..shown.len() {
            let ((seeds, keys), mut n) = (shown[i].split_at(self.seed_bytes(i)), 0);
            let mut party = Prepare::replay(&self.task, &self.on.key, i, &self.nonces[i], seeds, keys);
            while n < self.replies.len() && n <= first && self.repeats(&mut party, i, n) {
                n += 1;
            }
            if n < first {
                (named, first) = (Vec::new(), n);
            }
            if n == first && n < self.replies.len() {
                named.push(self.task.group.point(i));
            }
        }
        named
    }

    /// Whether the coordinator holds the messages of one round more than it has answered, as after an early failure.
    fn failed_early(&self) -> bool {
        self.digests.len() == self.replies.len() + 1
    }

    /// The findings from the disclosures. They are empty only if an honest batch failed by chance.
    pub fn identify(self, disclosures: &Messages) -> Findings {
        let (group, mut shown) = (&self.task.group, Vec::new());
        let mut found = complaints(group, &group.old, disclosures);
        for i in 0..group.size() {
            let (bytes, came) = heard(disclosures, i);
            if !came {
                found.silent.push(group.point(i));
            } else if bytes.len() == self.seed_bytes(i) + KEY * group.partners(i).len() {
                shown.push(bytes);
            } else if !blames(&group.old, group.point(i), &bytes) {
                found.cheaters.push(group.point(i));
            }
        }
        if shown.len() < group.size() || self.commitments.len() < group.size() || !self.failed_early() {
            return found;
        }
        for i in 0..group.size() {
            if !self.bound(i, &shown[i]) {
                found.cheaters.push(group.point(i));
            }
            for j in i + 1..group.size() {
                if has(&group.partners(i), j) && self.key(&shown[i], i, j) != self.key(&shown[j], j, i) {
                    found.disputes.push((group.point(i), group.point(j)));
                }
            }
        }
        if found.cheaters.is_empty() && found.disputes.is_empty() {
            found.cheaters = self.replay(&shown);
        }
        found
    }
}
