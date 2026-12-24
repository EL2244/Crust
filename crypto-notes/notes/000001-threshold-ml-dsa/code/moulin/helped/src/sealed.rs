//! The sealed layer of majority Moulin on the sessions of this crate. The deposit is the last message of a batch. The old
//! parties of a resharing go on tagging the transcript through round 6, or copies of all honest new parties would show
//! the key of the tags. The sound party of a batch must be a signer, and helpers count for nothing. Each wrapper also
//! runs an unsealed session.
use moulin_core::secret::Secret;
use moulin_majority::channel::empty;
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Messages, Turn};
use moulin_majority::ext::kem_key;
use moulin_majority::group::Group;
use moulin_majority::pairs::Greeting;
use moulin_majority::prepare::{self, placed};
use moulin_majority::sealed::{
    self, Chain, Layer, Opened, Preparing, Source, Stop, follow_keygen, inner_task, sealed_task,
};
use moulin_majority::select::Findings;
use moulin_majority::sign::Batch;
use moulin_majority::{Abort, Step, require};

use crate::committee::{named, ours, read_batch, signers, whole};
use crate::coordinator::{self, Follower};
use crate::deposit::Ready;
use crate::{keygen, reshare};

/// A party's side of a batch with its deposit.
pub struct Prepare(sealed::Prepare);

impl Prepare {
    /// Starts a sealed batch.
    pub fn start(share: &Share, task: &[u8], source: &Source) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(whole(share), Abort::Task)?;
            let Some(task) = read_batch(inner_task(task)?, &share.public) else { return Err(Abort::Task) };
            let (inner, message) = sealed::Prepare::start_on(share, task, source)?;
            Ok((Self(inner), message))
        })
    }

    /// Starts a batch with the layer off. The seed must be uniform and must serve once.
    pub fn unsealed(share: &Share, task: &[u8], seed: &[u8; 64]) -> Result<(Self, Vec<u8>), Abort> {
        require(whole(share), Abort::Task)?;
        let Some(task) = read_batch(task, &share.public) else { return Err(Abort::Task) };
        let (inner, message) = prepare::Prepare::start_on(share, task, seed)?;
        Ok((Self(sealed::Prepare::unsealed(inner)), message))
    }

    /// Takes a reply and gives the next message. A holder ends with its batch and its last message.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Option<Ready>>, Abort> {
        ct::wiped!(131_072, {
            match self.0.round(incoming)? {
                Step::Send(message) => Ok(Step::Send(message)),
                Step::Done(None, message) => Ok(Step::Done(None, message)),
                Step::Done(Some(batch), _) => {
                    let (mut ready, term) = Ready::deposit(batch, &signers(&self.0.early().task));
                    ready.named = named(&self.0.early().task);
                    let last = self.0.last(&ready.batch.ch, term);
                    Ok(Step::Done(Some(ready), last))
                }
            }
        })
    }

    /// Ends the batch on view tags in place of a reply.
    pub fn handed(self, tags: &[u8]) -> Abort {
        self.0.handed(tags)
    }

    /// Ends the batch on the coordinator's request.
    pub fn disclose(self) -> Option<Vec<u8>> {
        self.0.disclose()
    }
}

/// The coordinator's side of a batch with its deposit. It keeps the task, which names the signers, and the view tags
/// that it hands on.
pub struct Desk {
    rounds: Preparing,
    task: Task,
    hand: Vec<Vec<u8>>,
}

impl Desk {
    /// Starts a batch with the layer on or off, on a task that committee::batch gives for this sharing, and gives the
    /// task for its parties. It reads the task again from its bytes, as the parties do.
    pub fn start(on: &Shared, task: &Task, strings: [[u8; 64]; 2], sealed: bool) -> Option<(Self, Vec<u8>)> {
        let task = read_batch(&task.write(), on)?;
        let (rounds, bytes) = Preparing::start(on, task.clone(), strings, sealed);
        Some((Self { rounds, task, hand: Vec::new() }, bytes))
    }

    /// The parties whose messages the next call takes.
    pub fn group(&self) -> &Group {
        self.rounds.group()
    }

    /// Takes the messages of a round, up to the last reply.
    pub fn round(&mut self, messages: &Messages) -> Result<Turn<Batch>, Stop> {
        let turn = self.rounds.round(messages);
        if let Err(Stop::Hand(hand)) = &turn {
            self.hand = hand.clone();
        }
        turn
    }

    /// The findings from the answers of the parties to which it handed view tags, on the set of the task.
    pub fn handed(&self, answers: &Messages) -> Findings {
        sealed::handed(self.rounds.group(), &self.task.group.old, &self.hand, answers)
    }

    /// The findings from the disclosures.
    pub fn identify(self, disclosures: &Messages) -> Findings {
        self.rounds.identify(disclosures)
    }

    /// Takes the answers to the last reply of its own batch.
    pub fn collect(&self, batch: Batch, messages: &Messages) -> Result<Ready, Failure> {
        if batch.ch.session != self.rounds.channel().session {
            return Err(Failure::Abort(Abort::Task));
        }
        match self.rounds.open_last(messages) {
            Ok(opened) => coordinator::collect(batch, &self.task, &opened),
            Err(found) => Err(Failure::Found(found)),
        }
    }
}

/// A party's side of key generation.
pub struct KeyGen {
    pub(crate) inner: keygen::KeyGen,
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
            require(ours(committee), Abort::Task)?;
            let (inner, layer, message) = Layer::keygen(committee, kem_seed, task, source)?;
            Ok((Self { inner: keygen::KeyGen::on(inner), layer }, message))
        })
    }

    /// Key generation with the layer off, and the seed for its wide masks.
    pub fn unsealed(inner: keygen::KeyGen, seed: &[u8; 64]) -> Self {
        Self { inner, layer: Layer::off(seed) }
    }

    /// Takes a reply and gives the next message, as the inner call does.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Share>, Abort> {
        ct::wiped!(131_072, {
            let inner = &incoming[..self.layer.take(&mut self.inner.inner.ch, incoming)?];
            let seed = self.layer.wide_seed(self.inner.channel(), inner);
            match self.inner.round(inner, &seed)? {
                Step::Send(message) => Ok(Step::Send(self.layer.send(self.inner.channel(), false, message))),
                Step::Done(share, message) => {
                    Ok(Step::Done(share, self.layer.send(self.inner.channel(), false, message)))
                }
            }
        })
    }

    /// Passes if all parties say that they stored their shares.
    pub fn confirm(mut self, incoming: &[u8]) -> Result<(), Abort> {
        ct::wiped!(131_072, {
            let inner = self.layer.take(&mut self.inner.inner.ch, incoming)?;
            self.inner.confirm(&incoming[..inner])
        })
    }
}

/// An old or a new party's side of resharing.
pub struct Reshare {
    pub(crate) inner: reshare::Reshare,
    layer: Layer,
    /// Whether an old party has sent its term, and only tags.
    idle: bool,
}

impl Reshare {
    fn task(bytes: &[u8], from: &Shared, to: &Committee) -> Result<Task, Abort> {
        let mut apart = ours(&from.committee) && ours(to);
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

    /// Starts at an old party, which agrees to hand its key to this committee.
    pub fn give(
        share: &Share,
        to: &Committee,
        kem_seed: &[u8; 64],
        task: &[u8],
        source: &Source,
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(whole(share), Abort::Task)?;
            let (task, from) = (Self::task(task, &share.public, to)?, &share.public);
            let (keys, drawn) =
                (placed(share, &task.group), source.draw(task.group.kind, false, &kem_key(kem_seed)));
            let start = Greeting::sealed(&task, &from.committee, to, false, kem_seed, keys, &drawn)?;
            require(task.group.point(start.0.me) == share.index, Abort::Task)?;
            let (mut inner, message) = reshare::Reshare::new(task, from, to, start);
            inner.held = (Secret::new(share.mod_p.to_vec()), Secret::new(share.mod_q.to_vec()));
            Ok((Self { inner, layer: Layer::new(true), idle: false }, message))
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
            Ok((Self { inner, layer: Layer::new(true), idle: false }, message))
        })
    }

    /// Resharing with the layer off.
    pub fn unsealed(inner: reshare::Reshare) -> Self {
        Self { inner, layer: Layer::new(false), idle: false }
    }

    /// Takes a reply and gives the next message. An old party ends with none, and a new party with its share. Keys with
    /// old parties go with the message of round 6.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Option<Share>>, Abort> {
        ct::wiped!(131_072, {
            let step = self.step(incoming);
            if self.inner.ch.round == 6 {
                self.inner.forget();
            }
            step
        })
    }

    fn step(&mut self, incoming: &[u8]) -> Result<Step<Option<Share>>, Abort> {
        if self.idle {
            let last = self.inner.ch.round == 5;
            let message = self.layer.idle(&mut self.inner.ch, last, incoming)?;
            self.idle = !last;
            return Ok(if last { Step::Done(None, message) } else { Step::Send(message) });
        }
        let inner = self.layer.take(&mut self.inner.ch, incoming)?;
        match self.inner.round(&incoming[..inner])? {
            Step::Send(message) => Ok(Step::Send(self.layer.send(&self.inner.ch, false, message))),
            Step::Done(share, message) => {
                let message = self.layer.send(&self.inner.ch, false, message);
                self.idle = share.is_none() && self.layer.is_on();
                Ok(if self.idle { Step::Send(message) } else { Step::Done(share, message) })
            }
        }
    }

    /// Passes if all new parties say that they stored their shares.
    pub fn confirm(mut self, incoming: &[u8]) -> Result<(), Abort> {
        ct::wiped!(131_072, {
            let inner = self.layer.take(&mut self.inner.ch, incoming)?;
            self.inner.confirm(&incoming[..inner])
        })
    }
}

/// The coordinator's side of key generation or resharing.
pub struct Keying {
    inner: coordinator::Keying,
    chain: Chain,
    ended: bool,
}

impl Keying {
    /// Starts key generation with the layer on or off, and gives the task.
    pub fn keygen(committee: &Committee, sealed: bool) -> Option<(Self, Vec<u8>)> {
        if !ours(committee) {
            return None;
        }
        let (follower, bytes) = follow_keygen(committee, sealed);
        let inner = coordinator::Keying::on(Follower::KeyGen(Box::new(keygen::KeyGen::on(follower))));
        Some((Self { inner, chain: Chain::new(sealed), ended: false }, bytes))
    }

    /// Starts resharing from this set to a new committee with the layer on or off, and gives the task.
    pub fn reshare(from: &Shared, set: &[u8], to: &Committee, sealed: bool) -> Option<(Self, Vec<u8>)> {
        if !ours(&from.committee) || !ours(to) {
            return None;
        }
        let task = Task::reshare(from, set, to)?;
        let task = if sealed { sealed_task(task) } else { task };
        let inner =
            coordinator::Keying::on(Follower::Reshare(Box::new(reshare::Reshare::follow(&task, from, to))));
        Some((Self { inner, chain: Chain::new(sealed), ended: false }, task.write()))
    }

    /// Takes the messages of a round. Nobody is identified in these sessions.
    pub fn round(&mut self, messages: &Messages) -> Result<Turn<Shared>, Abort> {
        require(!self.ended, Abort::OutOfTurn)?;
        self.ended = true;
        let mut opened = Opened::default();
        let turn = if self.chain.encrypts() {
            opened = self.chain.open_keying(&self.inner.channel().group, messages)?;
            self.inner.round(&opened.messages)?
        } else {
            self.inner.round(messages)?
        };
        let session = self.inner.channel().session;
        match turn {
            Turn::Reply(reply) => {
                self.ended = false;
                Ok(Turn::Reply(self.chain.wrap(&session, &opened, reply)))
            }
            Turn::Done(mut shared, reply) => {
                if self.chain.is_on() {
                    shared.name = self.chain.view;
                }
                Ok(Turn::Done(shared, self.chain.wrap(&session, &opened, reply)))
            }
        }
    }
}
