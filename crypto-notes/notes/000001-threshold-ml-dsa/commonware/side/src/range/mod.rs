//! Range keys as the short-lived keys: all members share each key and its nonces, and any quorum signs.
//!
//! Each member coordinates its own slots under a key of its own, so it alone assigns the nonces of
//! that key. The list of a session holds fresh keys, which the vote keys certify.

mod desk;
mod jobs;
mod party;
mod pipe;
#[cfg(feature = "mocks")]
#[doc(hidden)]
#[path = "../../tests/twin/range/mod.rs"]
pub mod twin;

use crate::card::{Card, ENROL, statement};
use crate::engine::{Engine, Scheme};
use crate::ext::{self, Done, Work};
use crate::lead::Made;
use crate::nilas::Setup;
use crate::signer::{Coins, Seed, Voter};
use crate::view::{Io, View};
use crate::wire::Message;
use chain_core::bytes::{put_u64, same};
use chain_core::committee::faults;
use chain_core::{Digest, KEY, SIGNATURE};
use desk::Desk;
use jobs::{Finished, Job};
use nilas::list::List;
use party::Party;
use pipe::{Head, Pipe};
use range_keys::keygen::card_of_join_len;
use range_keys::shape::{CT_LEN, EK_LEN, KEY_BODY_LEN, SEED, SEED_LEN};
use range_keys::wire::packed;
use range_keys::{Group, Shape, Terms};
use zeroize::Zeroizing;

/// The kinds of [`Message::Piece`].
pub mod kind {
    /// The ten requests that make a key, in their order. A reply has the kind of its request plus
    /// [`REPLY`].
    pub const ENROL: u64 = 1;
    pub const HELLO: u64 = 2;
    pub const JOIN: u64 = 3;
    pub const DEAL: u64 = 4;
    pub const FRONTS: u64 = 5;
    pub const COUNT: u64 = 6;
    pub const SPARES: u64 = 7;
    pub const PLAN: u64 = 8;
    pub const OPEN: u64 = 9;
    pub const VOUCH: u64 = 10;
    pub const REPLY: u64 = 32;
    /// A parcel from its dealer to its receiver, and the repair of a missing one.
    pub const PARCEL: u64 = 11;
    pub const LACK: u64 = 12;
    pub const FETCH: u64 = 13;
    pub const SUPPLY: u64 = 14;
    pub const RELAY: u64 = 15;
    pub const LEAVE: u64 = 16;
    /// Signing: the request ahead of finality, tags and shares between members, and the repair.
    pub const READY: u64 = 17;
    pub const TAG: u64 = 18;
    pub const SHARE: u64 = 19;
    pub const OPENED: u64 = 20;
    pub const RESPONSE: u64 = 21;
    pub const ASK: u64 = 22;
    pub const STATE: u64 = 23;
    /// The member has no share that can serve.
    pub const GONE: u64 = 24;
}

/// Range keys.
pub enum Range {}

impl Scheme for Range {
    type Setup = Setup;
    type Engine = Ranged;
}

#[doc(hidden)]
pub struct Ranged {
    parts: Option<(Party, Desk)>,
    wire: Wire,
}

/// What both sides use to send and to compute.
struct Wire {
    pipe: Pipe,
    work: Vec<Job>,
}

/// The nonces to ask for: one for each slot and a sixteenth more for failed attempts, raised for the
/// dealers that are absent.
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
    voter.verify(place, &named, vote) && sound(key, OWN, &placed(&named, place), own)
}

/// What a session key signs: the statement of its enrolment and the place.
fn placed(named: &[u8], place: usize) -> Vec<u8> {
    let mut out = named.to_vec();
    out.push(place as u8);
    out
}

/// Spoils signatures, in tests: 1 at the enrolment, 2 at the join, 5 the seal of a dealing. With 3 the join gives
/// no signature, with 4 the vouch, and with 6 the deal.
#[cfg(feature = "mocks")]
pub static SPOILS: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[cfg(feature = "mocks")]
fn spoil(step: u8, signature: &mut [u8]) {
    if SPOILS.load(std::sync::atomic::Ordering::SeqCst) == step {
        signature[0] ^= 1;
    }
}

#[cfg(feature = "mocks")]
fn unsigned<T>(kind: u64, result: Result<T, range_keys::Abort>) -> Result<T, range_keys::Abort> {
    let spoils = SPOILS.load(std::sync::atomic::Ordering::SeqCst);
    let fails = [(3, kind::JOIN), (4, kind::VOUCH), (6, kind::DEAL)].contains(&(spoils, kind));
    result.and_then(|made| if fails { Err(range_keys::Abort::Identity) } else { Ok(made) })
}

/// Whether a signature under a session key passes. None of this node's leaves without this test.
fn sound(key: &[u8], context: &[u8], message: &[u8], signature: &[u8]) -> bool {
    mldsa::verify(mldsa::Set::MlDsa65, key, context, message, signature)
}

/// The key at the place of an absent member. Nobody holds it.
pub fn blank(terms: &crate::card::Terms, serial: u64, place: usize) -> Vec<u8> {
    let (mut key, mut named) = (vec![0; KEY], terms.encode());
    put_u64(&mut named, serial);
    named.push(place as u8);
    mldsa::Xof::labelled(b"side-signer/blank").with(&named).finish().squeeze(&mut key);
    key
}

/// Whether one of the strings is `key`.
fn among(known: &[Vec<u8>], key: &[u8]) -> bool {
    let mut found = false;
    for i in 0..known.len() {
        found |= same(&known[i], key);
    }
    found
}

/// The key that a place lists.
fn listed(key: &Option<Vec<u8>>, blank: &[u8], blanks: &[Vec<u8>], before: &[Vec<u8>]) -> Vec<u8> {
    match key {
        Some(key) if key.len() == KEY && !among(blanks, key) && !among(before, key) => key.clone(),
        _ => blank.to_vec(),
    }
}

/// The group of a session. A key of another length, or one that equals a blank or a key before it, counts as
/// absent.
pub fn group(
    deployment: &[u8; 32],
    terms: &crate::card::Terms,
    serial: u64,
    keys: &[Option<Vec<u8>>],
) -> Option<Group> {
    let mut blanks = Vec::new();
    for place in 0..keys.len() {
        blanks.push(blank(terms, serial, place));
    }
    let mut list = Vec::new();
    for place in 0..keys.len() {
        let key = listed(&keys[place], &blanks[place], &blanks, &list);
        list.push(key);
    }
    Group::new(deployment, &List::encode(mldsa::Set::MlDsa65, faults(keys.len()) + 1, u64::MAX, &list)).ok()
}

fn blanked(group: &Group, terms: &crate::card::Terms, serial: u64, place: usize) -> bool {
    same(group.list().key(place as u8 + 1), &blank(terms, serial, place))
}

/// Whether a request to deal flags a place that holds its blank.
fn flags_a_blank(group: &Group, terms: &crate::card::Terms, serial: u64, request: &[u8]) -> bool {
    let mut found = false;
    for place in 0..group.n() {
        found =
            found || (place < request.len() && request[place] == 1 && blanked(group, terms, serial, place));
    }
    found
}

/// The greatest length of a message of this kind.
fn length(group: &Group, shape: &Shape, kind: u64) -> usize {
    use kind::*;
    let (n, d, front) = (group.n(), group.f() + 1, front_len(group, shape));
    match kind {
        HELLO => 8 + n * ENTRY,
        DEAL => n * (1 + card_of_join_len(group)),
        FRONTS => n * (1 + front),
        PLAN => KEY_BODY_LEN + 3 * n + 32 * shape.nonces,
        PARCEL | SUPPLY | RELAY => CT_LEN + packed(shape.values(group)),
        LACK | LEAVE => n,
        kind if kind == REPLY + JOIN => n * EK_LEN + SIGNATURE,
        kind if kind == REPLY + DEAL => dealing_len(group, shape),
        kind if kind == REPLY + SPARES => packed(n * (SEED * shape.spares() + 2)),
        _ => ENTRY + 65 * n + SEED_LEN * d,
    }
}

fn lengths(group: &Group, shape: &Shape) -> [usize; 2 * kind::REPLY as usize] {
    let mut out = [0; 2 * kind::REPLY as usize];
    for kind in 0..out.len() {
        out.as_mut_slice()[kind] = length(group, shape, kind as u64);
    }
    out
}

/// Bytes of a front: header, seal and digests.
fn front_len(group: &Group, shape: &Shape) -> usize {
    group.header_len() + range_keys::shape::SEAL_LEN + 64 * shape.lots(group)
}

/// Bytes of a dealing without its parcels.
fn dealing_len(group: &Group, shape: &Shape) -> usize {
    front_len(group, shape) + shape.body_at(group, shape.lots(group))
}

/// The first half of a seed. It is filled on the heap, so that no frame holds it.
fn half(seed: &Seed) -> Box<Zeroizing<[u8; 32]>> {
    let mut out = Box::new(Zeroizing::new([0; 32]));
    out.copy_from_slice(&seed[..32]);
    out
}

/// A copy that is filled in the same way.
fn kept<const N: usize>(secret: &[u8; N]) -> Box<Zeroizing<[u8; N]>> {
    let mut out = Box::new(Zeroizing::new([0; N]));
    out.copy_from_slice(secret);
    out
}

/// The earlier of two times.
fn earlier(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (Some(a), None) => Some(a),
        (None, b) => b,
    }
}

/// The shift that the chain has reached.
fn shift(view: &View) -> u64 {
    view.top / view.config.ranges.shift
}

/// Whether a message of this kind is for the coordinator alone.
fn for_desk(kind: u64) -> bool {
    use kind::*;
    kind == LACK || kind == SUPPLY || kind == RESPONSE || kind == STATE || kind == GONE || kind >= REPLY
}

/// Members send each other parcels, tags and shares. All else comes from the coordinator alone.
fn for_party(head: Head, from: usize) -> bool {
    use kind::*;
    from == head.coordinator || head.kind == PARCEL || head.kind == TAG || head.kind == SHARE
}

impl Engine for Ranged {
    type Setup = Setup;

    fn new(setup: &Self::Setup, view: &View, voter: &impl Voter, _: &mut Io<impl Coins>) -> Option<Self> {
        if view.n < 4 || view.n > 128 {
            return None;
        }
        let terms = crate::card::Terms { domain: view.domain, coordinator: 0, generation: 0 };
        let group = group(&setup.deployment, &terms, 0, &vec![None; view.n])?;
        let most = shape(view, nonces(&group, view.config.slots, group.quorum()));
        if !most.fits(&group) {
            return None;
        }
        let pipe = Pipe::new(view.n, lengths(&group, &most));
        let mut parts = None;
        if let Some(me) = voter.me() {
            parts =
                Some((Party::new(me, view.n, most.nonces, setup), Desk::new(me, view.n, setup.deployment)));
        }
        Some(Self { parts, wire: Wire { pipe, work: Vec::new() } })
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
        match &self.parts {
            Some((party, _)) => party.runs(),
            None => 0,
        }
    }

    fn leads(&self, card: &Digest) -> bool {
        match &self.parts {
            Some((_, desk)) => desk.leads(card),
            None => false,
        }
    }

    fn barred(&self) -> Vec<usize> {
        match &self.parts {
            Some((_, desk)) => desk.barred(),
            None => Vec::new(),
        }
    }

    fn deadline(&self) -> Option<u64> {
        match &self.parts {
            Some((party, desk)) => {
                earlier(earlier(party.deadline(), desk.deadline()), self.wire.pipe.deadline())
            }
            None => None,
        }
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
        match &mut self.parts {
            Some((party, desk)) => self.wire.handle(party, desk, view, voter, from, message, io),
            None => None,
        }
    }

    fn plan(&mut self, view: &View, io: &mut Io<impl Coins>) {
        if let Some((party, desk)) = &mut self.parts {
            party.plan(view, &mut self.wire, io);
            desk.plan(view, &mut self.wire, io);
            self.wire.pipe.pump(view.config.ranges.pace, io);
        }
    }

    fn work(&mut self) -> Option<Work> {
        if self.wire.work.is_empty() { None } else { Some(jobs::boxed(self.wire.work.remove(0))) }
    }

    fn done(&mut self, view: &View, voter: &impl Voter, done: Done, io: &mut Io<impl Coins>) {
        if let Some((party, desk)) = &mut self.parts {
            match jobs::unboxed(done) {
                Some(Finished::Stepped(stepped)) => party.done(view, voter, stepped, &mut self.wire, io),
                Some(Finished::Turned(turned)) => desk.done(view, turned, &mut self.wire, io),
                None => {}
            }
        }
    }
}

impl Wire {
    fn send(&mut self, to: &[usize], head: Head, body: Vec<u8>, io: &mut Io<impl Coins>) {
        self.pipe.send(to, head, body, io);
    }

    /// Hands a whole message to the side that reads it.
    fn handle(
        &mut self,
        party: &mut Party,
        desk: &mut Desk,
        view: &View,
        voter: &impl Voter,
        from: usize,
        message: Message,
        io: &mut Io<impl Coins>,
    ) -> Option<Made> {
        use kind::*;
        let (head, body) = self.pipe.take(from, message)?;
        let leads = io.me == Some(head.coordinator);
        if for_desk(head.kind) {
            return desk.take(view, voter, from, head, body, self, io);
        }
        if head.kind == SHARE && leads {
            party.take(view, voter, from, head, body.clone(), self, io);
            return desk.take(view, voter, from, head, body, self, io);
        }
        if for_party(head, from) {
            party.take(view, voter, from, head, body, self, io);
        }
        if head.kind == TAG && leads {
            desk.echoed(from, head);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_flag_at_a_blank_place_is_seen() {
        let terms = crate::card::Terms { domain: [1; 48], coordinator: 0, generation: 0 };
        let keys = [Some(vec![1; KEY]), None, Some(vec![2; KEY]), Some(vec![2; KEY])];
        let group = group(&[0; 32], &terms, 7, &keys).unwrap();
        let flags = |request: &[u8]| flags_a_blank(&group, &terms, 7, request);
        assert!(!flags(&[1, 0, 1, 0]) && flags(&[1, 1, 1, 0]) && flags(&[1, 0, 1, 1]));
    }
}
