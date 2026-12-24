//! The part of a node that makes short-lived keys and signs with them.

use crate::alt::card::Card;
use crate::alt::lead::{Lead, Made};
use crate::alt::member::Member;
use crate::alt::signer::{Short, Voter};
use crate::alt::view::{Io, View};
use crate::alt::wire::Message;
use chain_core::Digest;
use std::any::Any;

/// A long computation, which runs off the node's thread.
pub type Work = Box<dyn FnOnce() -> Done + Send>;
/// Its result.
pub type Done = Box<dyn Any + Send>;

/// A way to make short-lived keys: each [`Short`] signer, or range keys.
pub trait Scheme: Send + 'static {
    /// What is the same for all terms.
    type Setup: Send + 'static;
    #[doc(hidden)]
    type Engine: Engine<Setup = Self::Setup>;
}

impl<S: Short> Scheme for S {
    type Setup = S::Setup;
    type Engine = Exact<S>;
}

/// The calls of the node. Messages come from members alone.
pub trait Engine: Send + Sized + 'static {
    type Setup;

    fn new(setup: &Self::Setup, view: &View, voter: &impl Voter, io: &mut Io) -> Option<Self>;
    /// The number of vouches on a card.
    fn vouches(view: &View) -> usize;
    /// Whether these members are the ones to vouch for the card.
    fn fits(card: &Card, vouchers: &[usize]) -> bool;
    /// The body of a vouch for the card with this digest.
    fn vouch(&self, card: &Card, digest: &Digest) -> Vec<u8>;
    fn runs(&self) -> usize;
    fn barred(&self) -> Vec<usize>;
    fn deadline(&self) -> Option<u64>;
    fn expire(&mut self, view: &View, now: u64);
    fn finalized(&mut self, view: &View, voter: &impl Voter, height: u64, header: Digest, io: &mut Io);
    fn handle(
        &mut self,
        view: &View,
        voter: &impl Voter,
        from: usize,
        message: Message,
        io: &mut Io,
    ) -> Option<Made>;
    fn plan(&mut self, view: &View, io: &mut Io);

    /// Whether this node coordinates a key with this card.
    fn leads(&self, _: &Digest) -> bool {
        false
    }

    fn work(&mut self) -> Option<Work> {
        None
    }

    fn done(&mut self, _: &View, _: &impl Voter, _: Done, _: &mut Io) {}
}

/// Keys of a set of members who all take part in each step.
pub struct Exact<S: Short> {
    short: S,
    parts: Option<(Member<S>, Lead<S>)>,
}

impl<S: Short> Engine for Exact<S> {
    type Setup = S::Setup;

    fn new(setup: &S::Setup, view: &View, voter: &impl Voter, io: &mut Io) -> Option<Self> {
        let short = S::new(setup, voter.committee(), &view.domain, view.signers)?;
        Some(Self { short, parts: voter.me().map(|me| (Member::new(me, view.n), Lead::new(me, view.n, io))) })
    }

    fn vouches(view: &View) -> usize {
        view.signers
    }

    fn fits(card: &Card, vouchers: &[usize]) -> bool {
        card.signers.contains(&card.terms.coordinator) && vouchers == card.signers
    }

    fn vouch(&self, card: &Card, _: &Digest) -> Vec<u8> {
        self.short.vouch(card)
    }

    fn runs(&self) -> usize {
        self.parts.as_ref().map_or(0, |(member, _)| member.runs())
    }

    fn leads(&self, card: &Digest) -> bool {
        self.parts.as_ref().is_some_and(|(_, lead)| lead.leads(card))
    }

    fn barred(&self) -> Vec<usize> {
        self.parts.as_ref().map_or_else(Vec::new, |(_, lead)| lead.barred())
    }

    fn deadline(&self) -> Option<u64> {
        self.parts.as_ref()?.1.deadline()
    }

    fn expire(&mut self, view: &View, now: u64) {
        if let Some((member, _)) = &mut self.parts {
            member.expire(view, now);
        }
    }

    fn finalized(&mut self, view: &View, voter: &impl Voter, height: u64, header: Digest, io: &mut Io) {
        if let Some((member, lead)) = &mut self.parts {
            member.advance(view, &self.short, voter, io);
            lead.finalized(view, height, header);
        }
    }

    fn handle(
        &mut self,
        view: &View,
        voter: &impl Voter,
        from: usize,
        message: Message,
        io: &mut Io,
    ) -> Option<Made> {
        let (short, (member, lead)) = (&self.short, self.parts.as_mut()?);
        match message {
            Message::Invite { serial, slot, keep } => {
                member.invite(view, short, from, serial, slot, &keep, io)
            }
            Message::Request { serial, round, height, body } => {
                member.request(view, short, voter, from, serial, round, height, body, io);
            }
            Message::Opening { coordinator, round, body } => {
                member.opening(short, from, coordinator, round, body, io);
            }
            Message::Refuse { serial, round } => lead.refused(from, serial, round),
            Message::Reply { serial, round, vouch, body } => {
                return lead.reply(view, short, voter, from, serial, round, vouch, body, io);
            }
            _ => {}
        }
        None
    }

    fn plan(&mut self, view: &View, io: &mut Io) {
        if let Some((_, lead)) = &mut self.parts {
            lead.plan(view, &self.short, io);
        }
    }
}
