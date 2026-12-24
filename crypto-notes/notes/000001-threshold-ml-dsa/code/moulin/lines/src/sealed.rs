//! The sealed layer of majority Moulin around both batches and the batch of four. Online phases stay as they are.
#![allow(clippy::result_large_err)]
use moulin_majority::Abort;
use moulin_majority::channel::Channel;
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Messages, Turn};
use moulin_majority::group::{Group, has};
use moulin_majority::prepare::Program;
use moulin_majority::sealed::{Chain, Opened, Prepare, Source, Stop, inner_task, sealed_task};
use moulin_majority::select::Findings;
use moulin_majority::sign::Batch;

use crate::batch::{self, Lines};
use crate::coordinator;
use crate::four;
use crate::packed::{self, Packed};
use crate::suite::{Accepted, Suite};

/// Starts a batch under the suite that the party accepts, on a set of at most this many parties.
pub fn start<A: Accepted>(
    share: &Share,
    task: &[u8],
    source: &Source,
    most: usize,
) -> Result<(Prepare<Lines<A>>, Vec<u8>), Abort> {
    Prepare::start_on(share, batch::admit(share, inner_task(task)?, &A::SUITE, most)?, source)
}

/// Starts a packed batch on at most this many parties and slots.
pub fn start_packed<A: Accepted>(
    share: &Share,
    task: &[u8],
    source: &Source,
    most: [usize; 2],
) -> Result<(Prepare<Packed<A>>, Vec<u8>), Abort> {
    Prepare::start_on(share, packed::admit(share, inner_task(task)?, &A::SUITE, most)?, source)
}

/// Starts the batch of four. The coordinator of majority Moulin leads it.
pub fn start_four(share: &Share, task: &[u8], source: &Source) -> Result<(Prepare, Vec<u8>), Abort> {
    Prepare::start_on(share, four::admit(share, inner_task(task)?)?, source)
}

/// The coordinator's side of a batch, with the layer on or off.
pub struct Preparing<P> {
    inner: coordinator::Preparing<P>,
    chain: Chain,
    ended: bool,
}

impl<P: Program> Preparing<P> {
    /// Starts a batch on an inner task of this suite, and gives the task for its parties. Under another suite it takes
    /// no round.
    pub fn start(
        on: &Shared,
        task: Task,
        suite: &Suite,
        strings: [[u8; 64]; 2],
        sealed: bool,
    ) -> (Self, Vec<u8>) {
        let task = if sealed { sealed_task(task) } else { task };
        let under =
            if task.group.k == 0 { batch::is_under(&task, suite) } else { packed::is_under(&task, suite) };
        let (inner, bytes) = coordinator::Preparing::start(on, task, suite, strings);
        (Self { inner, chain: Chain::new(sealed), ended: !under }, bytes)
    }

    /// The follower's channel.
    pub fn channel(&self) -> &Channel {
        self.inner.channel()
    }

    /// The parties whose messages the next call takes.
    pub fn group(&self) -> &Group {
        self.inner.group()
    }

    /// The places that send their last message now: those that hold no output, at the commit point.
    fn leaving(&self) -> Vec<usize> {
        let (group, mut out) = (self.group(), Vec::new());
        for i in 0..if self.inner.follower.is_early() { 0 } else { group.size() } {
            if !has(&group.holders, i) {
                out.push(i);
            }
        }
        out
    }

    fn turn(&mut self, messages: &Messages) -> Result<Turn<Batch>, Stop> {
        let mut opened = Opened::default();
        let turn = if self.chain.encrypts() {
            opened = self.chain.open(self.group(), &self.inner.task.group.old, &self.leaving(), messages)?;
            self.inner.round(&opened.messages)
        } else {
            self.inner.round(messages)
        };
        let session = self.channel().session;
        match turn.map_err(Stop::Failed)? {
            Turn::Reply(reply) => Ok(Turn::Reply(self.chain.wrap(&session, &opened, reply))),
            Turn::Done(mut batch, reply) => {
                let reply = self.chain.wrap(&session, &opened, reply);
                if self.chain.is_on() {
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

    /// The findings from the disclosures, which open only under the tags of all parties on the failure.
    pub fn identify(self, disclosures: &Messages) -> Findings {
        match self.chain.open_failed(&self.inner.task.group, &self.channel().session, disclosures) {
            Ok(shown) => self.inner.identify(&shown),
            Err(found) => found,
        }
    }
}
