//! Range keys beside a second form, not an independent one. Each call runs on both with the same coins, and
//! any difference in what they send, report or draw panics. The second form takes these rules from the crate:
//! a key of another length counts as absent, a join, deal or vouch with no signature sets the mark, and so
//! does a seal that fails its test, the attempts that wear a key are counted in a row, a key that is replaced ends
//! the attempt that it has begun, and an attempt stays for the wait after its second repair.

#[path = "second/mod.rs"]
mod alt;

use crate::card::Card;
use crate::engine::{Engine, Scheme};
use crate::ext::{Done, Work};
use crate::lead::Made;
use crate::nilas::Setup;
use crate::range::{Ranged, kind};
use crate::signer::{Coins, Seed, Voter};
use crate::view::{Io, View};
use crate::wire::Message;
use chain_core::Digest;
use std::collections::VecDeque;
use zeroize::Zeroizing;

/// Both forms if RANGE_TWIN is set. Else the crate's form alone, but `vouches` and `fits` still compare both.
pub const ASKED: u8 = 0;
/// Both forms.
pub const ALWAYS: u8 = 1;
/// The control: the second form reads the height of each request to sign as one more.
pub const SKEWED: u8 = 2;

pub enum Twin<const MODE: u8> {}

impl<const MODE: u8> Scheme for Twin<MODE> {
    type Setup = Setup;
    type Engine = Both<MODE>;
}

pub struct Both<const MODE: u8> {
    lib: Ranged,
    alt: Option<alt::Ranged>,
    members: Vec<Digest>,
}

#[derive(Default)]
struct Tape(VecDeque<Result<Seed, u64>>);

/// Draws from the node's coins and keeps a copy.
struct Record<'a, G>(&'a mut Io<G>, &'a mut Tape);

impl<G> crate::ext::Sealed for Record<'_, G> {}

impl crate::ext::Sealed for &mut Tape {}

impl<G: Coins> Coins for Record<'_, G> {
    fn seed(&mut self) -> Zeroizing<Seed> {
        let seed = self.0.seed();
        self.1.0.push_back(Ok(*seed));
        seed
    }

    fn serial(&mut self) -> u64 {
        let serial = self.0.serial();
        self.1.0.push_back(Err(serial));
        serial
    }
}

impl Coins for &mut Tape {
    fn seed(&mut self) -> Zeroizing<Seed> {
        Zeroizing::new(self.0.pop_front().expect("no more draws").expect("a seed is due"))
    }

    fn serial(&mut self) -> u64 {
        self.0.pop_front().expect("no more draws").expect_err("a number is due")
    }
}

fn shown(made: &Option<Made>) -> String {
    match made {
        Some(Made::Card { card, vouches }) => format!("{card:?} {vouches:?}"),
        Some(Made::Signed { height, header, card, signature }) => {
            format!("{height} {header:?} {card:?} {signature:?}")
        }
        None => String::new(),
    }
}

/// Runs one call on both forms, compares their effects, and hands them on.
macro_rules! both {
    ($self:ident, $io:ident, |$engine:ident, $inner:ident, $second:ident| $call:expr) => {{
        let Some(alt) = &mut $self.alt else {
            let ($engine, $inner, $second) = (&mut $self.lib, $io, false);
            return $call;
        };
        let (mut tape, me, now) = (Tape::default(), $io.me, $io.now);
        let mut first = Io::new(&[0; 48], $self.members.clone(), now, Record($io, &mut tape));
        first.me = me;
        let made = {
            let ($engine, $inner, $second) = (&mut $self.lib, &mut first, false);
            $call
        };
        let (out, own) = (std::mem::take(&mut first.out), std::mem::take(&mut first.own));
        let mut again = Io::new(&[0; 48], $self.members.clone(), now, &mut tape);
        again.me = me;
        let before = {
            let ($engine, $inner, $second) = (&mut *alt, &mut again, true);
            $call
        };
        assert!(format!("{out:?}") == format!("{:?}", again.out) && own == again.own, "the forms send alike");
        assert!(tape.0.is_empty(), "the forms draw alike");
        $io.out.extend(out);
        $io.own.extend(own);
        assert_eq!(
            ($self.lib.runs(), $self.lib.barred(), $self.lib.deadline()),
            (alt.runs(), alt.barred(), alt.deadline())
        );
        (made, before)
    }};
}

impl<const MODE: u8> Engine for Both<MODE> {
    type Setup = Setup;

    fn new(setup: &Setup, view: &View, voter: &impl Voter, io: &mut Io<impl Coins>) -> Option<Self> {
        let members = voter.committee().members().iter().map(|member| member.id).collect();
        let lib = Ranged::new(setup, view, voter, io);
        if MODE == ASKED && std::env::var_os("RANGE_TWIN").is_none() {
            return Some(Self { lib: lib?, alt: None, members });
        }
        let alt = alt::Ranged::new(setup, view, voter, io);
        assert_eq!(lib.is_some(), alt.is_some());
        Some(Self { lib: lib?, alt, members })
    }

    fn vouches(view: &View) -> usize {
        assert_eq!(Ranged::vouches(view), alt::Ranged::vouches(view));
        Ranged::vouches(view)
    }

    fn fits(card: &Card, vouchers: &[usize]) -> bool {
        assert_eq!(Ranged::fits(card, vouchers), alt::Ranged::fits(card, vouchers), "the forms fit alike");
        Ranged::fits(card, vouchers)
    }

    fn vouch(&self, card: &Card, digest: &Digest) -> Vec<u8> {
        let body = self.lib.vouch(card, digest);
        assert!(self.alt.as_ref().is_none_or(|alt| alt.vouch(card, digest) == body), "the forms vouch alike");
        body
    }

    fn runs(&self) -> usize {
        self.lib.runs()
    }

    fn leads(&self, card: &Digest) -> bool {
        assert!(self.alt.as_ref().is_none_or(|alt| alt.leads(card) == self.lib.leads(card)));
        self.lib.leads(card)
    }

    fn barred(&self) -> Vec<usize> {
        self.lib.barred()
    }

    fn deadline(&self) -> Option<u64> {
        self.lib.deadline()
    }

    fn expire(&mut self, view: &View, now: u64) {
        self.lib.expire(view, now);
        if let Some(alt) = &mut self.alt {
            alt.expire(view, now);
            assert_eq!(self.lib.runs(), alt.runs());
        }
    }

    fn finalized(
        &mut self,
        view: &View,
        voter: &impl Voter,
        at: u64,
        header: Digest,
        io: &mut Io<impl Coins>,
    ) {
        both!(self, io, |engine, io, _second| engine.finalized(view, voter, at, header, io));
    }

    fn handle(
        &mut self,
        view: &View,
        voter: &impl Voter,
        from: usize,
        message: Message,
        io: &mut Io<impl Coins>,
    ) -> Option<Made> {
        let skewed = |second: bool| match message.clone() {
            Message::Piece { coordinator, serial, kind: kind::READY, about, total, offset, body }
                if second && MODE == SKEWED =>
            {
                Message::Piece {
                    coordinator,
                    serial,
                    kind: kind::READY,
                    about: about + 1,
                    total,
                    offset,
                    body,
                }
            }
            message => message,
        };
        let (made, before) =
            both!(self, io, |engine, io, second| engine.handle(view, voter, from, skewed(second), io));
        assert!(shown(&made) == shown(&before), "the forms report alike");
        made
    }

    fn plan(&mut self, view: &View, io: &mut Io<impl Coins>) {
        both!(self, io, |engine, io, _second| engine.plan(view, io));
    }

    fn work(&mut self) -> Option<Work> {
        let Some(alt) = &mut self.alt else { return self.lib.work() };
        let (lib, alt) = (self.lib.work(), alt.work());
        assert_eq!(lib.is_some(), alt.is_some());
        let (lib, alt) = (lib?, alt?);
        Some(Work::new(move || (lib.run(), alt.run())))
    }

    fn done(&mut self, view: &View, voter: &impl Voter, done: Done, io: &mut Io<impl Coins>) {
        let mut parts = match done.take::<(Done, Done)>() {
            Ok((lib, alt)) => [Some(lib), Some(alt)],
            Err(done) => [Some(done), None],
        };
        both!(self, io, |engine, io, second| {
            if let Some(done) = parts[usize::from(second)].take() {
                engine.done(view, voter, done, io);
            }
        });
    }
}
