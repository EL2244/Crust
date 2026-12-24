//! The part of a node that makes short-lived keys and signs with them.

use crate::card::Card;
use crate::ext::{Done, Work};
use crate::lead::{Lead, Made};
use crate::member::Member;
use crate::signer::{Coins, Short, Voter};
use crate::view::{Io, View};
use crate::wire::Message;
use chain_core::Digest;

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

    fn new(setup: &Self::Setup, view: &View, voter: &impl Voter, io: &mut Io<impl Coins>) -> Option<Self>;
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
    fn finalized(
        &mut self,
        view: &View,
        voter: &impl Voter,
        height: u64,
        header: Digest,
        io: &mut Io<impl Coins>,
    );
    fn handle(
        &mut self,
        view: &View,
        voter: &impl Voter,
        from: usize,
        message: Message,
        io: &mut Io<impl Coins>,
    ) -> Option<Made>;
    fn plan(&mut self, view: &View, io: &mut Io<impl Coins>);

    /// Whether this node coordinates a key with this card.
    fn leads(&self, _: &Digest) -> bool {
        false
    }

    fn work(&mut self) -> Option<Work> {
        None
    }

    fn done(&mut self, _: &View, _: &impl Voter, _: Done, _: &mut Io<impl Coins>) {}
}

/// Keys of a set of members who all take part in each step.
pub struct Exact<S: Short> {
    short: S,
    parts: Option<(Member<S>, Lead<S>)>,
}

impl<S: Short> Engine for Exact<S> {
    type Setup = S::Setup;

    fn new(setup: &S::Setup, view: &View, voter: &impl Voter, io: &mut Io<impl Coins>) -> Option<Self> {
        let short = S::new(setup, voter.committee(), &view.domain, view.signers)?;
        let parts = match voter.me() {
            Some(me) => Some((Member::new(me, view.n), Lead::new(me, view.n, io))),
            None => None,
        };
        Some(Self { short, parts })
    }

    fn vouches(view: &View) -> usize {
        view.signers
    }

    fn fits(card: &Card, vouchers: &[usize]) -> bool {
        card.signers.contains(&card.terms.coordinator) && *vouchers == card.signers[..]
    }

    fn vouch(&self, card: &Card, _: &Digest) -> Vec<u8> {
        self.short.vouch(card)
    }

    fn runs(&self) -> usize {
        match &self.parts {
            Some(parts) => parts.0.runs(),
            None => 0,
        }
    }

    fn leads(&self, card: &Digest) -> bool {
        match &self.parts {
            Some(parts) => parts.1.leads(card),
            None => false,
        }
    }

    fn barred(&self) -> Vec<usize> {
        match &self.parts {
            Some(parts) => parts.1.barred(),
            None => Vec::new(),
        }
    }

    fn deadline(&self) -> Option<u64> {
        self.parts.as_ref()?.1.deadline()
    }

    fn expire(&mut self, view: &View, now: u64) {
        if let Some((member, _)) = &mut self.parts {
            member.expire(view, now);
        }
    }

    fn finalized(
        &mut self,
        view: &View,
        voter: &impl Voter,
        height: u64,
        header: Digest,
        io: &mut Io<impl Coins>,
    ) {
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
        io: &mut Io<impl Coins>,
    ) -> Option<Made> {
        let short = &self.short;
        let Some((member, lead)) = &mut self.parts else {
            return None;
        };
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

    fn plan(&mut self, view: &View, io: &mut Io<impl Coins>) {
        if let Some((_, lead)) = &mut self.parts {
            lead.plan(view, &self.short, io);
        }
    }
}
