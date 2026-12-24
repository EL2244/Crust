//! The parties' side of the sealed layer.
use moulin_core::hash::prf;
use moulin_core::secret::Secret;

use super::{MARK, Source, close, expected, inner_task, sealed_task, taggers, unwrap};
use crate::channel::{Channel, Entry, chained, empty, same};
use crate::committee::{Committee, KEY, Share, Shared, Task};
use crate::ext::kem_key;
use crate::group::{span, without};
use crate::pairs::Greeting;
use crate::prepare::{self, Early, Either, Program, placed};
use crate::sign::Batch;
use crate::suite::{FAILED_STREAM, FAILED_TAG, SEALED_SEED, VIEW_STREAM, VIEW_TAG};
use crate::wire::parts;
use crate::{Abort, Step, keygen, require, reshare};

/// The layer at one party: whether it is on, the sum of tags that the next reply must hold, and in key generation the
/// secret from which the wide masks come.
pub struct Layer {
    on: bool,
    due: Entry,
    secret: Entry,
}

impl Layer {
    /// The layer, on or off.
    pub fn new(on: bool) -> Self {
        Self { on, due: empty(), secret: empty() }
    }

    /// The layer off in key generation, with the seed for its wide masks.
    pub fn off(seed: &[u8; 64]) -> Self {
        Self { on: false, due: empty(), secret: Secret::new(seed.to_vec()) }
    }

    /// Starts sealed key generation.
    pub fn keygen(
        committee: &Committee,
        kem_seed: &[u8; 64],
        task: &[u8],
        source: &Source,
    ) -> Result<(keygen::KeyGen, Self, Vec<u8>), Abort> {
        require(sealed_task(Task::keygen(committee)).write() == task, Abort::Task)?;
        Self::keygen_on(committee, kem_seed, Task::keygen(committee), source)
    }

    /// The same on an inner task, which a crate above this one has formed.
    pub fn keygen_on(
        committee: &Committee,
        kem_seed: &[u8; 64],
        task: Task,
        source: &Source,
    ) -> Result<(keygen::KeyGen, Self, Vec<u8>), Abort> {
        let expected = sealed_task(task);
        let drawn = source.draw(expected.group.kind, false, &kem_key(kem_seed));
        let (ch, greeting, first) =
            Greeting::sealed(&expected, committee, committee, false, kem_seed, empty(), &drawn)?;
        let (mut inner, message) = keygen::KeyGen::new(committee, ch, greeting, first);
        inner.task = expected;
        Ok((inner, Self { on: true, due: empty(), secret: Secret::new(drawn[KEY..].to_vec()) }, message))
    }

    /// Whether the layer is on.
    pub fn is_on(&self) -> bool {
        self.on
    }

    /// The length of the inner reply. A failure ends the session.
    pub fn take(&mut self, ch: &mut Channel, incoming: &[u8]) -> Result<usize, Abort> {
        if !self.on {
            return Ok(incoming.len());
        }
        let inner = unwrap(ch, &core::mem::take(&mut self.due), incoming);
        if inner.is_err() {
            ch.close();
        }
        inner
    }

    /// The seed of the wide masks, on the inner reply to round 23. The secret then goes.
    pub fn wide_seed(&mut self, ch: &Channel, inner: &[u8]) -> Secret<[u8; 64]> {
        let mut seed = Secret::new([0; 64]);
        if ch.round == 23 && self.secret.len() == 64 {
            let (secret, [start, end]) = (core::mem::take(&mut self.secret), parts(inner));
            if self.on {
                let view = chained(&ch.view, &inner[start..end], &ch.tail);
                prf(&secret, SEALED_SEED, &[&view, &ch.group.number(ch.me)]).fill(&mut seed[..]);
            } else {
                seed.copy_from_slice(&secret);
            }
        }
        seed
    }

    /// The message under the tags of all who are still in the session. No reply follows a last message.
    fn close(&mut self, ch: &Channel, last: bool, message: Vec<u8>) -> Vec<u8> {
        let among = taggers(&ch.group, ch.round);
        let (out, due) = close(ch, VIEW_TAG, VIEW_STREAM, &ch.view, &among, last, &Secret::new(message));
        self.due = due;
        out
    }

    /// The message as it leaves.
    pub fn send(&mut self, ch: &Channel, last: bool, message: Vec<u8>) -> Vec<u8> {
        if self.on && ch.round >= 3 { self.close(ch, last, message) } else { message }
    }

    /// The answer to the view tags that the coordinator hands over in place of a reply: a complaint against the first
    /// party whose tag is false.
    pub fn handed(&self, ch: &Channel, tags: &[u8]) -> Abort {
        let (others, mut first) = (without(&span(0, ch.group.size()), ch.me), ch.group.size());
        if self.due.is_empty() || tags.len() != MARK * others.len() {
            return Abort::OutOfTurn;
        }
        for k in 0..others.len() {
            let due = expected(ch, others[k]);
            if !same(&due[..], &tags[MARK * k..MARK * (k + 1)]) && first == ch.group.size() {
                first = others[k];
            }
        }
        if first < ch.group.size() { Abort::Complaint(ch.group.point(first)) } else { Abort::OutOfTurn }
    }

    /// A round of a party whose inner session has ended, and which still tags the transcript.
    pub fn idle(&mut self, ch: &mut Channel, last: bool, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        require(!self.due.is_empty(), Abort::OutOfTurn)?;
        let [start, end] = parts(&incoming[..self.take(ch, incoming)?]);
        (ch.view, ch.round) = (chained(&ch.view, &incoming[start..end], &ch.tail), ch.round + 1);
        Ok(self.close(ch, last, Vec::new()))
    }
}

/// A party's side of a batch.
pub struct Prepare<P = Either> {
    inner: prepare::Prepare<P>,
    layer: Layer,
    /// Whether the batch has failed, or has taken its last step.
    failed: bool,
}

impl Prepare {
    /// Starts a sealed batch on the coordinator's task.
    pub fn start(share: &Share, task: &[u8], source: &Source) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(share.public.committee.is_own(), Abort::Task)?;
            match Task::read_batch(inner_task(task)?, &share.public) {
                Some(task) => Self::start_on(share, task, source),
                None => Err(Abort::Task),
            }
        })
    }
}

impl<P: Program> Prepare<P> {
    /// The same on the inner task, which the caller has read and accepts.
    pub fn start_on(share: &Share, task: Task, source: &Source) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            let drawn = source.draw(task.group.kind, false, share.public.committee.key(share.index));
            let (inner, message) = prepare::Prepare::start_sealed(share, sealed_task(task), drawn)?;
            Ok((Self { inner, layer: Layer::new(true), failed: false }, message))
        })
    }

    /// A batch with the layer off.
    pub fn unsealed(inner: prepare::Prepare<P>) -> Self {
        Self { inner, layer: Layer::new(false), failed: false }
    }

    /// What the engines read.
    pub fn early(&self) -> &Early {
        self.inner.early()
    }

    /// Takes a reply and gives the next message, as the inner call does. A batch that has failed or ended takes no
    /// reply and no handed tags.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Option<Batch>>, Abort> {
        ct::wiped!(131_072, {
            require(!core::mem::replace(&mut self.failed, true), Abort::OutOfTurn)?;
            let taken = self.layer.take(self.inner.channel(), incoming);
            if taken.is_err() {
                // On a closed channel the inner call fails, and erases.
                self.inner.channel().close();
                let _ = self.inner.round(&[]);
            }
            let inner = taken?;
            Ok(match self.inner.round(&incoming[..inner])? {
                Step::Send(message) => {
                    self.failed = false;
                    Step::Send(self.layer.send(&self.inner.early().ch, false, message))
                }
                Step::Done(None, message) => {
                    Step::Done(None, self.layer.send(&self.inner.early().ch, true, message))
                }
                done => done,
            })
        })
    }

    /// A further message among the holders after the last reply, on the channel of the ready batch.
    pub fn last(&mut self, ch: &Channel, message: Vec<u8>) -> Vec<u8> {
        ct::wiped!(131_072, { if self.layer.on { self.layer.close(ch, true, message) } else { message } })
    }

    /// Ends the batch on the view tags that the coordinator hands over in place of a reply. The answer is a complaint
    /// against the first party whose tag is false.
    pub fn handed(self, tags: &[u8]) -> Abort {
        ct::wiped!(131_072, {
            if self.failed { Abort::OutOfTurn } else { self.layer.handed(&self.inner.early().ch, tags) }
        })
    }

    /// Whether the batch has not reached the commit point.
    pub fn is_early(&self) -> bool {
        self.inner.is_early()
    }

    /// Ends the batch on the coordinator's request. The disclosure opens only under the tags of all parties on the
    /// failure.
    pub fn disclose(self) -> Option<Vec<u8>> {
        ct::wiped!(131_072, {
            if !self.layer.on {
                return self.inner.disclose();
            } else if self.failed {
                return None;
            }
            let ch = self.inner.early().ch.rest();
            let shown = Secret::new(self.inner.disclose()?);
            Some(
                close(&ch, FAILED_TAG, FAILED_STREAM, &ch.session, &span(0, ch.group.size()), true, &shown).0,
            )
        })
    }
}

/// A party's side of key generation.
pub struct KeyGen {
    inner: keygen::KeyGen,
    layer: Layer,
}

impl KeyGen {
    /// Starts sealed key generation.
    pub fn start(
        committee: &Committee,
        kem_seed: &[u8; 64],
        task: &[u8],
        source: &Source,
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(committee.is_own(), Abort::Task)?;
            let (inner, layer, message) = Layer::keygen(committee, kem_seed, task, source)?;
            Ok((Self { inner, layer }, message))
        })
    }

    /// Key generation with the layer off, and the seed for its wide masks.
    pub fn unsealed(inner: keygen::KeyGen, seed: &[u8; 64]) -> Self {
        Self { inner, layer: Layer::off(seed) }
    }

    /// Takes a reply and gives the next message, as the inner call does.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Share>, Abort> {
        ct::wiped!(131_072, {
            let inner = &incoming[..self.layer.take(&mut self.inner.ch, incoming)?];
            let seed = self.layer.wide_seed(&self.inner.ch, inner);
            match self.inner.round(inner, &seed)? {
                Step::Send(message) => Ok(Step::Send(self.layer.send(&self.inner.ch, false, message))),
                Step::Done(share, message) => {
                    Ok(Step::Done(share, self.layer.send(&self.inner.ch, false, message)))
                }
            }
        })
    }

    /// Passes if all parties say that they stored their shares.
    pub fn confirm(mut self, incoming: &[u8]) -> Result<(), Abort> {
        ct::wiped!(131_072, {
            let inner = self.layer.take(&mut self.inner.ch, incoming)?;
            self.inner.confirm(&incoming[..inner])
        })
    }
}

/// An old or a new party's side of resharing.
pub struct Reshare {
    inner: reshare::Reshare,
    layer: Layer,
}

impl Reshare {
    fn task(bytes: &[u8], from: &Shared, to: &Committee) -> Result<Task, Abort> {
        let mut apart = from.committee.is_own() && to.is_own();
        for i in 1..to.n() + 1 {
            for j in 1..from.committee.n() + 1 {
                apart = apart && to.key(i as u8) != from.committee.key(j as u8);
            }
        }
        require(apart, Abort::Task)?;
        match Task::read_reshare(inner_task(bytes)?, from, to) {
            Some(task) => Ok(sealed_task(task)),
            None => Err(Abort::Task),
        }
    }

    /// Starts at an old party, which agrees to hand its key to this committee. The two committees list no key in common.
    pub fn give(
        share: &Share,
        to: &Committee,
        kem_seed: &[u8; 64],
        task: &[u8],
        source: &Source,
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            let task = Self::task(task, &share.public, to)?;
            let (keys, drawn) =
                (placed(share, &task.group), source.draw(task.group.kind, false, &kem_key(kem_seed)));
            let start = Greeting::sealed(&task, &share.public.committee, to, false, kem_seed, keys, &drawn)?;
            require(task.group.point(start.0.me) == share.index, Abort::Task)?;
            let (mut inner, message) = reshare::Reshare::new(task, &share.public, to, start);
            inner.held = (Secret::new(share.mod_p.to_vec()), Secret::new(share.mod_q.to_vec()));
            Ok((Self { inner, layer: Layer::new(true) }, message))
        })
    }

    /// Starts at a new party, which trusts the public part of the old sharing.
    pub fn take(
        from: &Shared,
        to: &Committee,
        kem_seed: &[u8; 64],
        task: &[u8],
        source: &Source,
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            let task = Self::task(task, from, to)?;
            let drawn = source.draw(task.group.kind, true, &kem_key(kem_seed));
            let start = Greeting::sealed(&task, &from.committee, to, true, kem_seed, empty(), &drawn)?;
            let (inner, message) = reshare::Reshare::new(task, from, to, start);
            Ok((Self { inner, layer: Layer::new(true) }, message))
        })
    }

    /// Resharing with the layer off.
    pub fn unsealed(inner: reshare::Reshare) -> Self {
        Self { inner, layer: Layer::new(false) }
    }

    /// Takes a reply and gives the next message, as the inner call does. With its last message an old party erases the
    /// pair keys of the run and the sum of tags.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Option<Share>>, Abort> {
        ct::wiped!(131_072, {
            let inner = self.layer.take(&mut self.inner.ch, incoming)?;
            match self.inner.step(&incoming[..inner])? {
                Step::Send(message) => Ok(Step::Send(self.layer.send(&self.inner.ch, false, message))),
                Step::Done(share, message) => {
                    let message = self.layer.send(&self.inner.ch, share.is_none(), message);
                    if share.is_none() {
                        (self.inner.ch.pair_keys, self.layer.due) = (empty(), empty());
                    }
                    Ok(Step::Done(share, message))
                }
            }
        })
    }

    /// Passes if all new parties say that they stored their shares.
    pub fn confirm(mut self, incoming: &[u8]) -> Result<(), Abort> {
        ct::wiped!(131_072, {
            let inner = self.layer.take(&mut self.inner.ch, incoming)?;
            self.inner.confirm(&incoming[..inner])
        })
    }
}

#[cfg(test)]
mod tests;
