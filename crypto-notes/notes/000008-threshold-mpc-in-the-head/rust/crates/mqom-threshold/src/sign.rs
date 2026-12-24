//! The two signing rounds.

use crate::answer;
use crate::key::label;
use crate::record::{A, MAC_KEY, Record, table_pads, ticket_pads};
use crate::{
    KeyShare, MALFORMED, PartyId, PartySet, Presignature, Share, Sid, Sources, Store, array, decode, encode,
    members, sources,
};
use mqom::challenge::Challenge;
use mqom::hash::{self, Prefix};
use mqom::{Hidden, PublicKey, tree};
use tf_core::guard::{guarded, guarded_deep};
use tf_core::{Gf128, ct, shake::tagged_hash};
use tf_net::{Error, Net, Result, cheat, ensure};

const OUTSIDE: Error = Error::Refused("this signer is not in the quorum");
const NO_COUNTER: Error = Error::Abort("the search for a valid counter");

fn ensure_mac(passed: bool) -> Result<()> {
    ensure(passed, "the MAC of the ticket")
}

/// What a signer has decided to sign, and with whom. None of it may be taken from a [`Presignature`],
/// which is kept on untrusted storage.
#[derive(Clone, Copy, Debug)]
pub struct Order<'a> {
    /// The presignature to use.
    pub sid: Sid,
    /// The signers that answer round 1, this one among them.
    pub quorum: PartySet,
    /// The message.
    pub message: &'a [u8],
}

/// Shows one signer that a quorum has consented to a message: the hidden value, and that signer's
/// MAC of the hidden value and the message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ticket {
    pub(crate) a: Hidden,
    pub(crate) mac: Gf128,
}

impl Ticket {
    /// The encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        [encode(&self.a), encode(&[self.mac])].concat()
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        let [a @ .., mac]: [_; A + 1] = decode(bytes)?.try_into().map_err(|_| MALFORMED)?;
        Ok(Self { a, mac })
    }
}

/// The two digests of a message.
pub(crate) struct Digests {
    /// What the scheme signs.
    mu: hash::Digest,
    /// What the MACs and the store bind: a digest of the key and `mu`.
    pub bound: [u8; 32],
}

impl Digests {
    pub fn new(key: &PublicKey, message: &[u8]) -> Self {
        let mu = hash::message(message);
        Self { mu, bound: tagged_hash("tmqom message", &[&label(key), &mu]).bytes() }
    }

    fn halves(&self) -> [Gf128; 2] {
        [Gf128::from_bytes(array(&self.bound, 0)), Gf128::from_bytes(array(&self.bound, 16))]
    }

    /// The value at this digest of anything that is laid out like the coefficients of a ticket.
    pub fn evaluate(&self, coefficients: &[Gf128]) -> Vec<Gf128> {
        answer::evaluate(coefficients, &self.halves())
    }

    pub fn challenge(&self, key: &PublicKey, prefix: &Prefix, a: &Hidden) -> Result<Challenge> {
        Challenge::find(key.set(), prefix.signature_id(a, &self.mu)).ok_or(NO_COUNTER)
    }
}

/// A quorum that may use presignature `sid`, from this signer's own record: the only one under
/// [`Rule::Allot`](crate::Rule), all signers under `Overlap`, and none under `External`.
pub fn default_quorum(key: &KeyShare, store: &dyn Store, sid: Sid) -> Result<Option<PartySet>> {
    guarded(|| {
        Record::load(key, store, &sources(), sid).map(|record| record.rule.quorum(&sid, record.sharing))
    })
}

/// Round 1: consents to the message and durably binds the presignature to it, whether or not a
/// signature comes of it. It can be repeated for the same message only.
///
/// Calling it is the approval of `order`. It fails unless the [rule](crate::Rule) of the presignature
/// allows the quorum.
pub fn round1(key: &KeyShare, store: &dyn Store, order: &Order) -> Result<Share> {
    guarded(|| {
        let mut share = consent(key, store, &sources(), order.sid, order.quorum, order.message)?;
        cheat::point_elements("round 1", &mut share.values);
        Ok(share)
    })
}

fn consent<S: Store + ?Sized>(
    key: &KeyShare,
    store: &S,
    sources: &Sources,
    sid: Sid,
    quorum: PartySet,
    message: &[u8],
) -> Result<Share> {
    let (record, digests) =
        (Record::load(key, store, sources, sid)?, Digests::new(key.public_key(), message));
    record.rule.check(&sid, record.sharing, quorum)?;
    if !quorum.contains(key.me()) {
        return Err(OUTSIDE);
    }
    store.bind(sid, digests.bound)?;

    let mut pads = record.seed.expand(key, &sid, ticket_pads(record.sharing));
    // These masks cancel only if the whole quorum answers for this quorum and this message.
    let mut masks = masks(key, &sid, &members(record.sharing.holders), quorum, &digests.bound);
    let values = answer::first(&pads, &digests.halves(), &members(quorum), key.me(), &masks);
    ct::wipe(&mut pads);
    ct::wipe(&mut masks);
    Ok(Share { party: key.me(), values })
}

/// A mask as long as the answer for each other member of the quorum.
fn masks(key: &KeyShare, sid: &Sid, signers: &[PartyId], quorum: PartySet, digest: &[u8; 32]) -> Vec<Gf128> {
    let (members, length) = (members(quorum), A + signers.len());
    let mut masks = Vec::with_capacity(members.len() * length);
    for i in 0..members.len() {
        if members[i] != key.me() {
            let mut mask = key.mask(members[i], sid, signers, quorum, digest);
            for _ in 0..length {
                masks.push(Gf128::from_bytes(mask.bytes()));
            }
        }
    }
    masks
}

/// Round 2: releases this signer's share of what the challenge selects. It changes no state, can be
/// repeated, and does not require this signer to have taken part in round 1.
pub fn round2(key: &KeyShare, store: &dyn Store, sid: Sid, message: &[u8], ticket: &Ticket) -> Result<Share> {
    guarded(|| respond(key, store, sid, message, ticket).map(|(share, _)| share))
}

fn respond(
    key: &KeyShare,
    store: &dyn Store,
    sid: Sid,
    message: &[u8],
    ticket: &Ticket,
) -> Result<(Share, Challenge)> {
    let (mut share, challenge) = release(key, store, &sources(), sid, message, ticket)?;
    cheat::point_elements("round 2", &mut share.values);
    Ok((share, challenge))
}

fn release<S: Store + ?Sized>(
    key: &KeyShare,
    store: &S,
    sources: &Sources,
    sid: Sid,
    message: &[u8],
    ticket: &Ticket,
) -> Result<(Share, Challenge)> {
    let (record, digests) =
        (Record::load(key, store, sources, sid)?, Digests::new(key.public_key(), message));
    let (mut rows, mut mac_key) = (record.seed.expand(key, &sid, 0..MAC_KEY), [Gf128::ZERO; MAC_KEY]);
    mac_key.copy_from_slice(&rows);
    ct::wipe(&mut rows);
    ensure_mac(answer::authentic(&mac_key, &ticket.a, &digests.halves(), ticket.mac))?;

    // The signer finds the counter itself: whoever picks it can steer which leaves stay hidden.
    let (challenge, params) =
        (digests.challenge(key.public_key(), &record.prefix, &ticket.a)?, key.public_key().set());
    let mut pads = record.seed.expand(key, &sid, table_pads(record.sharing, params));
    let values = tree::select(params, challenge.leaves(), &pads);
    ct::wipe(&mut pads);
    Ok((Share { party: key.me(), values }, challenge))
}

/// Runs both rounds over `net`, which connects exactly the quorum, and returns the verified signature.
/// Each signer acts as its own coordinator.
pub fn sign(
    net: &mut Net,
    key: &KeyShare,
    store: &dyn Store,
    presignature: &Presignature,
    order: &Order,
) -> Result<Vec<u8>> {
    guarded_deep(|| sign_inner(net, key, store, presignature, order))
}

fn sign_inner(
    net: &mut Net,
    key: &KeyShare,
    store: &dyn Store,
    presignature: &Presignature,
    order: &Order,
) -> Result<Vec<u8>> {
    let &Order { sid, quorum, message } = order;
    if quorum.len() != net.parties() || quorum.position(key.me()) != Some(net.me()) {
        return Err(Error::Refused("the channels do not connect this signer to the quorum"));
    }
    let position = presignature.signers().position(key.me()).filter(|_| presignature.sid() == sid);
    let position = position.ok_or(Error::Refused("the public part belongs to another presignature"))?;
    let exchange = |net: &mut Net, share: Share| -> Result<Vec<Share>> {
        let shares = net.exchange(&share.to_bytes())?;
        quorum.iter().zip(shares).map(|(party, bytes)| Share::from_bytes(party, &bytes)).collect()
    };

    net.meter().stage("store");
    let share = round1(key, store, order)?;
    net.meter().stage("sign");
    let ticket = presignature.tickets(key.public_key(), message, &exchange(net, share)?)?[position];
    let (share, challenge) = respond(key, store, sid, message, &ticket)?;
    let shares = exchange(net, share)?;
    net.meter().stage("combine");
    presignature.assemble(key.public_key(), message, &ticket, &challenge, &shares)
}
