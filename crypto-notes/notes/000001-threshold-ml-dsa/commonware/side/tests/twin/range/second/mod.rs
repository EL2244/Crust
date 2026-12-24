//! The module range in a second form, which is not translated to Lean.
#![allow(dead_code)]

mod desk;
mod party;
mod pipe;

use crate::card::{Card, ENROL, statement};
use crate::engine::Engine;
use crate::ext::{self, Done, Work};
use crate::lead::Made;
use crate::nilas::Setup;
use crate::signer::{Coins, Seed, Voter};
use crate::view::{Io, View};
use crate::wire::Message;
use chain_core::bytes::put_u64;
use chain_core::committee::faults;
use chain_core::{Digest, KEY, SIGNATURE};
use desk::Desk;
use nilas::list::List;
use party::Party;
use pipe::{Head, Pipe};
use range_keys::keygen::card_of_join_len;
use range_keys::shape::{CT_LEN, EK_LEN, KEY_BODY_LEN, SEED, SEED_LEN};
use range_keys::wire::packed;
use range_keys::{Group, Shape, Terms};
use std::collections::VecDeque;
use zeroize::Zeroizing;

pub use crate::range::kind;

#[doc(hidden)]
pub struct Ranged {
    parts: Option<(Party, Desk)>,
    wire: Wire,
}

/// What both sides use to send and to compute.
struct Wire {
    pipe: Pipe,
    work: VecDeque<Work>,
}

/// The nonces to ask for: one for each slot, and a sixteenth and four more for failed attempts, raised for
/// the dealers that are absent, up to the row's cap.
fn nonces(group: &Group, slots: u64, present: usize) -> usize {
    ((slots + slots / 16 + 4) as usize * group.n()).div_ceil(present).min(group.row().cap as usize)
}

fn shape(view: &View, nonces: usize) -> Shape {
    let (spare_nonces, spare_keys) = view.config.ranges.spares;
    Shape { nonces, spare_nonces, spare_keys }
}

/// The chain's terms go into the note. The dates stay open, since the chain's terms fix the heights.
pub fn terms(terms: &crate::card::Terms) -> Terms {
    Terms { not_before: 0, not_after: u64::MAX, note: terms.encode() }
}

/// The statement by which a vote key certifies a key for one session.
pub fn enrolment(terms: &crate::card::Terms, serial: u64, key: &[u8]) -> Vec<u8> {
    let mut named = terms.encode();
    put_u64(&mut named, serial);
    named.extend_from_slice(key);
    statement(ENROL, &ext::hash(b"side-signer/session", &named))
}

/// The context under which a session key signs its own enrolment and place.
pub const OWN: &[u8] = b"side-signer/own";
/// Bytes of an entry: the session key, the signature of the vote key, and that of the session key.
pub const ENTRY: usize = KEY + 2 * SIGNATURE;

/// Whether the member at `place` has certified the key of this entry, and holds it.
fn enrolled(voter: &impl Voter, terms: &crate::card::Terms, serial: u64, place: usize, entry: &[u8]) -> bool {
    if entry.len() != ENTRY {
        return false;
    }
    let (key, vote, own) = (&entry[..KEY], &entry[KEY..KEY + SIGNATURE], &entry[KEY + SIGNATURE..]);
    let named = enrolment(terms, serial, key);
    voter.verify(place, &named, vote)
        && mldsa::verify(mldsa::Set::MlDsa65, key, OWN, &[&named[..], &[place as u8]].concat(), own)
}

use crate::range::{SPOILS, unsigned};

/// Whether a signature under this node's session key passes. None leaves without this test.
fn sound(key: &[u8], context: &[u8], message: &[u8], signature: &mut [u8]) -> bool {
    #[cfg(feature = "mocks")]
    if SPOILS.load(std::sync::atomic::Ordering::SeqCst) == 1 + u8::from(context != OWN) {
        signature[0] ^= 1;
    }
    mldsa::verify(mldsa::Set::MlDsa65, key, context, message, signature)
}

/// The key at the place of an absent member. Nobody holds it.
pub fn blank(terms: &crate::card::Terms, serial: u64, place: usize) -> Vec<u8> {
    let (mut key, named) =
        (vec![0; KEY], [&terms.encode()[..], &serial.to_be_bytes(), &[place as u8]].concat());
    mldsa::Xof::labelled(b"side-signer/blank").with(&named).finish().squeeze(&mut key);
    key
}

/// The group of a session. A key that equals a blank or a key before it counts as absent.
pub fn group(
    deployment: &[u8; 32],
    terms: &crate::card::Terms,
    serial: u64,
    keys: &[Option<&[u8]>],
) -> Option<Group> {
    let blanks: Vec<Vec<u8>> = (0..keys.len()).map(|place| blank(terms, serial, place)).collect();
    let mut listed: Vec<Vec<u8>> = Vec::new();
    for (key, blank) in keys.iter().zip(&blanks) {
        let fresh =
            key.filter(|key| key.len() == KEY && blanks.iter().chain(&listed).all(|known| known != key));
        listed.push(fresh.unwrap_or(blank).to_vec());
    }
    Group::new(deployment, &List::encode(mldsa::Set::MlDsa65, faults(keys.len()) + 1, u64::MAX, &listed)).ok()
}

/// Whether a request to deal flags a place that holds its blank.
fn flags_a_blank(group: &Group, terms: &crate::card::Terms, serial: u64, request: &[u8]) -> bool {
    let blanked = |place: usize| group.list().key(place as u8 + 1) == blank(terms, serial, place);
    (0..group.n()).any(|place| request.get(place) == Some(&1) && blanked(place))
}

/// The greatest length of a message of each kind.
fn lengths(group: &Group, shape: &Shape) -> [usize; 2 * kind::REPLY as usize] {
    use kind::*;
    let (n, d, front) = (group.n(), group.f() + 1, front_len(group, shape));
    std::array::from_fn(|kind| match kind as u64 {
        HELLO => 8 + n * ENTRY,
        DEAL => n * (1 + card_of_join_len(group)),
        FRONTS => n * (1 + front),
        PLAN => KEY_BODY_LEN + 3 * n + 32 * shape.nonces,
        PARCEL | SUPPLY | RELAY => CT_LEN + packed(shape.values(group)),
        LACK | LEAVE => n,
        kind if kind == REPLY + JOIN => n * EK_LEN + SIGNATURE,
        kind if kind == REPLY + DEAL => front + shape.body_at(group, shape.lots(group)),
        kind if kind == REPLY + SPARES => packed(n * (SEED * shape.spares() + 2)),
        _ => ENTRY + 65 * n + SEED_LEN * d,
    })
}

/// Bytes of a front: header, seal and digests.
fn front_len(group: &Group, shape: &Shape) -> usize {
    group.header_len() + range_keys::shape::SEAL_LEN + 64 * shape.lots(group)
}

fn half(seed: &Seed) -> Zeroizing<[u8; 32]> {
    Zeroizing::new(std::array::from_fn(|i| seed[i]))
}

/// The shift that the chain has reached.
fn shift(view: &View) -> u64 {
    view.top / view.config.ranges.shift
}

impl Engine for Ranged {
    type Setup = Setup;

    fn new(setup: &Self::Setup, view: &View, voter: &impl Voter, _: &mut Io<impl Coins>) -> Option<Self> {
        let terms = crate::card::Terms { domain: view.domain, coordinator: 0, generation: 0 };
        let sized = (4..=128).contains(&view.n);
        let group = group(&setup.deployment, &terms, 0, &vec![None; sized.then_some(view.n)?])?;
        let most = shape(view, nonces(&group, view.config.slots, group.quorum()));
        let pipe = Pipe::new(view.n, lengths(&group, most.fits(&group).then_some(&most)?));
        let parts = voter
            .me()
            .map(|me| (Party::new(me, view.n, most.nonces, setup), Desk::new(me, view.n, setup.deployment)));
        Some(Self { parts, wire: Wire { pipe, work: VecDeque::new() } })
    }

    fn vouches(view: &View) -> usize {
        faults(view.n) + 1
    }

    fn fits(card: &Card, _: &[usize]) -> bool {
        card.signers.is_empty()
    }

    fn vouch(&self, _: &Card, digest: &Digest) -> Vec<u8> {
        crate::card::statement(crate::card::VOUCH, digest)
    }

    fn runs(&self) -> usize {
        self.parts.as_ref().map_or(0, |(party, _)| party.runs())
    }

    fn leads(&self, card: &Digest) -> bool {
        self.parts.as_ref().is_some_and(|(_, desk)| desk.leads(card))
    }

    fn barred(&self) -> Vec<usize> {
        self.parts.as_ref().map_or_else(Vec::new, |(_, desk)| desk.barred())
    }

    fn deadline(&self) -> Option<u64> {
        let (party, desk) = self.parts.as_ref()?;
        [party.deadline(), desk.deadline(), self.wire.pipe.deadline()].into_iter().flatten().min()
    }

    fn expire(&mut self, view: &View, now: u64) {
        if let Some((party, _)) = &mut self.parts {
            party.expire(view, now);
        }
    }

    fn finalized(
        &mut self,
        view: &View,
        _: &impl Voter,
        height: u64,
        header: Digest,
        io: &mut Io<impl Coins>,
    ) {
        if let Some((party, desk)) = &mut self.parts {
            party.finalized(view, &mut self.wire, io);
            desk.finalized(view, height, header, io.now);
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
        use kind::*;
        let (party, desk) = self.parts.as_mut()?;
        let (head, body) = self.wire.pipe.take(from, message)?;
        match head.kind {
            LACK | SUPPLY | RESPONSE | STATE | GONE | REPLY.. => {
                return desk.take(view, voter, from, head, body, &mut self.wire, io);
            }
            SHARE if io.me == Some(head.coordinator) => {
                party.take(view, voter, from, head, body.clone(), &mut self.wire, io);
                return desk.take(view, voter, from, head, body, &mut self.wire, io);
            }
            PARCEL | TAG | SHARE => party.take(view, voter, from, head, body, &mut self.wire, io),
            _ if from == head.coordinator => party.take(view, voter, from, head, body, &mut self.wire, io),
            _ => {}
        }
        if head.kind == TAG && io.me == Some(head.coordinator) {
            desk.echoed(from, head);
        }
        None
    }

    fn plan(&mut self, view: &View, io: &mut Io<impl Coins>) {
        if let Some((party, desk)) = &mut self.parts {
            party.plan(view, &mut self.wire, io);
            desk.plan(view, &mut self.wire, io);
            self.wire.pipe.pump(view.config.ranges.pace, io);
        }
    }

    fn work(&mut self) -> Option<Work> {
        self.wire.work.pop_front()
    }

    fn done(&mut self, view: &View, voter: &impl Voter, done: Done, io: &mut Io<impl Coins>) {
        let Some((party, desk)) = &mut self.parts else {
            return;
        };
        match done.take::<party::Stepped>() {
            Ok(stepped) => party.done(view, voter, stepped, &mut self.wire, io),
            Err(done) => {
                if let Ok(turned) = done.take::<desk::Turned>() {
                    desk.done(view, turned, &mut self.wire, io);
                }
            }
        }
    }
}

impl Wire {
    fn send(
        &mut self,
        to: impl IntoIterator<Item = usize>,
        head: Head,
        body: Vec<u8>,
        io: &mut Io<impl Coins>,
    ) {
        self.pipe.send(to, head, body, io);
    }
}
