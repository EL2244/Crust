//! The sealed batches as a party's host runs them. A batch starts from a kept share, knows its sharing and its suite,
//! and is dropped whole after a failed test in a phase.
#![allow(clippy::result_large_err)]
use moulin_core::hash::Digest;
use moulin_majority::host::{Kept, Keys, StoreKey};
use moulin_majority::prepare::{Either, Program};
use moulin_majority::sealed::{self as layer, Source};
use moulin_majority::sign::{Batch, Signing};
use moulin_majority::{Abort, Step, key_file, require};

use crate::batch::Lines;
use crate::packed::{self, Packed};
use crate::sealed;
use crate::suite::{Accepted, Suite};

/// A party's side of a batch. An error or the last step drops the session with its keys.
pub struct Prepare<P> {
    inner: Option<Running<P>>,
    sharing: Digest,
    blocks: Option<&'static Suite>,
}

type Running<P> = std::boxed::Box<layer::Prepare<P>>;

fn started<P>(
    kept: &Kept,
    blocks: Option<&'static Suite>,
    (inner, first): (layer::Prepare<P>, Vec<u8>),
) -> (Prepare<P>, Vec<u8>) {
    (Prepare { inner: Some(Running::new(inner)), sharing: kept.public().name, blocks }, first)
}

/// Starts a batch under the suite that the party accepts, on a set of at most this many parties. Keys and source are
/// those of the host for this committee, as in moulin-majority.
pub fn start<A: Accepted>(
    kept: &Kept,
    keys: &Keys,
    task: &[u8],
    source: Source,
    most: usize,
) -> Result<(Prepare<Lines<A>>, Vec<u8>), Abort> {
    ct::wiped!(131_072, {
        Ok(started(kept, None, sealed::start(kept.batch_on(keys, &source)?, task, &source, most)?))
    })
}

/// Starts a packed batch on at most this many parties and slots.
pub fn start_packed<A: Accepted>(
    kept: &Kept,
    keys: &Keys,
    task: &[u8],
    source: Source,
    most: [usize; 2],
) -> Result<(Prepare<Packed<A>>, Vec<u8>), Abort> {
    ct::wiped!(131_072, {
        let inner = sealed::start_packed(kept.batch_on(keys, &source)?, task, &source, most)?;
        Ok(started(kept, Some(const { &A::SUITE }), inner))
    })
}

/// Starts the batch of four, which the caller counts as one block.
pub fn start_four(
    kept: &Kept,
    keys: &Keys,
    task: &[u8],
    source: Source,
) -> Result<(Prepare<Either>, Vec<u8>), Abort> {
    ct::wiped!(131_072, {
        Ok(started(kept, None, sealed::start_four(kept.batch_on(keys, &source)?, task, &source)?))
    })
}

impl<P: Program> Prepare<P> {
    /// Takes a reply and gives the next message. A holder ends with its batch.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Option<Held>>, Abort> {
        ct::wiped!(131_072, {
            let (sharing, blocks) = (self.sharing, self.blocks);
            let ready = |batch: Batch| {
                let seat = (batch.ch.session, batch.ch.me);
                Held::new(Ready { batch: Some(Box::new(batch)), sharing, blocks, seat })
            };
            let mut run = self.inner.take().ok_or(Abort::OutOfTurn)?;
            Ok(match run.round(incoming)? {
                Step::Send(message) => {
                    self.inner = Some(run);
                    Step::Send(message)
                }
                Step::Done(batch, message) => Step::Done(batch.map(ready), message),
            })
        })
    }

    /// The answer to handed tags.
    pub fn handed(self, tags: &[u8]) -> Abort {
        self.inner.map_or(Abort::OutOfTurn, |run| run.handed(tags))
    }

    /// The disclosure, if the batch gives one.
    pub fn disclose(self) -> Option<Vec<u8>> {
        self.inner?.disclose()
    }
}

/// A party's ready batch. It lies in a box, so that its empty place takes along no old bytes of the stack.
pub struct Ready {
    batch: Option<Box<Batch>>,
    sharing: Digest,
    blocks: Option<&'static Suite>,
    /// The identifier of the batch and the own place, which outlast the batch.
    seat: (Digest, usize),
}

/// A ready batch as a round gives it, so that the empty place of a helper is one word and takes along no old bytes.
pub type Held = std::boxed::Box<Ready>;

impl Ready {
    /// The name of the sharing.
    pub fn sharing(&self) -> &Digest {
        &self.sharing
    }

    /// Starts a phase on a message that the caller has approved, under this context, for the named sharing. In a packed
    /// batch the last byte of the request names the block.
    pub fn sign(
        &mut self,
        approved: &Digest,
        request: &[u8],
        context: &[u8],
        message: &[u8],
    ) -> Result<(Signing, Vec<u8>), Abort> {
        require(*approved == self.sharing, Abort::Task)?;
        require(context.len() < 256, Abort::Task)?;
        let message = &[&[0, context.len() as u8], context, message].concat();
        let batch = self.batch.as_mut().ok_or(Abort::OutOfTurn)?;
        match self.blocks {
            None => batch.sign(request, message),
            Some(suite) => packed::sign(batch, suite, *request.last().ok_or(Abort::Task)?, request, message),
        }
    }

    /// Starts a phase on the key file of the own share, under its mark. A packed batch signs no key file.
    pub fn sign_key_file(
        &mut self,
        kept: &Kept,
        key: &StoreKey,
        mark: &Digest,
        request: &[u8],
    ) -> Result<(Signing, Vec<u8>), Abort> {
        require(self.blocks.is_none(), Abort::Task)?;
        require(kept.public().name == self.sharing, Abort::Task)?;
        let old = kept.marked_old(key, mark).ok_or(Abort::Task)?;
        key_file::sign(self.batch.as_mut().ok_or(Abort::OutOfTurn)?, kept.share(), old, request)
    }

    /// Takes a reply in a phase on this batch, and gives the next message. A phase is erased once it has ended or
    /// failed, and so is each phase of this batch that comes after the drop. A phase of another batch stays as it is.
    pub fn round(&mut self, phase: &mut Signing, incoming: &[u8]) -> Result<Step<()>, Abort> {
        require(phase.seat() == self.seat, Abort::Task)?;
        let step = self.batch.as_ref().map_or(Err(Abort::OutOfTurn), |batch| phase.round(batch, incoming));
        if !matches!(step, Ok(_) | Err(Abort::OutOfTurn)) {
            self.batch = None;
        }
        if self.batch.is_none() || matches!(step, Ok(Step::Done(..))) {
            phase.erase();
        }
        step
    }
}
