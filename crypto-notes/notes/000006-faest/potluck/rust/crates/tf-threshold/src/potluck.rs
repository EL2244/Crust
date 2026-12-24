//! Potluck: two online rounds, and the very signature that a single signer would make.
//!
//! [`presign`] runs ahead of time, for a *pool* of at least `t` signers, normally the whole group.
//! Who takes part in signing is decided only once there is a message:
//!
//! 1. The coordinator names a *quorum* of the pool, whose members consent with [`round1`]. Their
//!    answers give it a [`Ticket`] for each signer, which is good for this message only.
//! 2. Any `t` signers answer their tickets with [`round2`], and the coordinator combines the answers.
//!
//! The coordinator is not trusted. With [`sign`], each signer is its own coordinator.
//!
//! # No reuse
//!
//! **The caller must ensure that no presignature gets the consent of two quorums for different
//! messages, which would reveal the key.** Each signer consents to one message only, but it cannot see
//! what other quorums did. Nothing here depends on how the signers ensure this, and they can decide
//! after presigning. It is enough that, for each presignature, all honest signers accept only
//!
//! * the message that a shared log or counter assigns to it; or
//! * the quorum that it was allotted to, even when retrying the same message; or
//! * quorums `Q` with `2 |Q| >= |pool| + t`, since any two of those share an honest signer.
//!
//! Each signer applies the rule itself, and rules must not be mixed for one presignature. A log must
//! withstand the coordinator and `t - 1` corrupt signers, and not only crashes. An attempt that seems to
//! have failed may have succeeded for a corrupt signer, so a presignature is never reassigned.
//!
//! # Upgrades
//!
//! A presignature works only with the [source code](SOURCE_CHECKSUM) that made it. After any change,
//! signers refuse all earlier presignatures, used or not, and should erase them. Key shares are still
//! accepted, but a key should not be kept across a change to the signature scheme itself.

pub use crate::sharing::Share;

use crate::codec::{MALFORMED, Reader, SecretBytes, encode, take_rows};
use crate::prover::{self, Coefficients, Public};
use crate::session::{self, Purpose, Session};
use crate::sharing::{Sharing, weight};
use crate::store::check_store;
use crate::{Access, KeyShare, NodeCode, PartySet, Request, SOURCE_CHECKSUM, Sid, Store};
use faest::challenge::{Chall3, LastHash};
use faest::hash::{Chall2, Digest};
use faest::params::DEGREE;
use faest::{Params, PublicKey, Variant};
use std::ops::Range;
use tf_core::guard::{guarded, guarded_deep};
use tf_core::{BitMatrix, Gf128, bits, ct, prg::os_random, shake::tagged_hash};
use tf_mpc::{Abb, Shared};
use tf_net::{Error, Net, Result, cheat, ensure};

/// What the parties agreed on about a presignature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Terms {
    signers: PartySet,
    threshold: usize,
    node_code: NodeCode,
}

tf_core::spare!(Terms { signers, threshold, node_code });

impl Terms {
    /// The byte after the threshold is reserved and must be 0. A record with any other value is refused.
    fn to_bytes(self) -> Vec<u8> {
        [&self.signers.to_bytes()[..], &[self.threshold as u8, 0, self.node_code.id()]].concat()
    }

    fn read(reader: &mut Reader) -> Result<Self> {
        let (signers, threshold) = (PartySet::from_bytes(reader.array()?), reader.byte()?.into());
        let [0, node_code] = reader.array()? else { return Err(MALFORMED) };
        let node_code = NodeCode::from_id(node_code).ok_or(MALFORMED)?;
        Access::from(threshold)
            .fits(signers.len())
            .then_some(Self { signers, threshold, node_code })
            .ok_or(MALFORMED)
    }

    fn sharing(self) -> Sharing {
        Sharing { holders: self.signers, threshold: self.threshold }
    }

    fn layout(self, params: &Params) -> Layout {
        let end = MAC_KEY + DEGREE + 3 * self.signers.len();
        Layout { ticket_pads: MAC_KEY..end, node_pads: end..end + self.node_code.rows(params) }
    }
}

/// The public part of a presignature, which only the coordinator needs.
///
/// Signers never rely on it, so it can be kept on untrusted storage.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Presignature {
    public: Public,
    terms: Terms,
    /// The corrections that share the tickets.
    shared_tickets: Vec<Gf128>,
    /// The corrections that share the tree.
    shared_nodes: Vec<Gf128>,
}

tf_core::spare!(Presignature { public, terms, shared_tickets, shared_nodes });

/// Makes a batch of presignatures. The whole committee calls this and gets the public parts; a
/// signer also puts its secrets in `store`.
pub fn presign(
    abb: &mut dyn Abb,
    key: &KeyShare,
    store: &dyn Store,
    request: &Request,
) -> Result<Vec<Presignature>> {
    guarded_deep(|| presign_inner(abb, key, store, request))
}

fn presign_inner(
    abb: &mut dyn Abb,
    key: &KeyShare,
    store: &dyn Store,
    request: &Request,
) -> Result<Vec<Presignature>> {
    check_store(store, key)?;
    let session = Session::agree(abb.net(), key, request, Purpose::Presign)?;
    let (sids, signers) = (session.sids(), session.signers());
    let (params, node_code) = (key.public_key().scheme.params, request.node_code);
    let terms = Terms { signers, threshold: key.threshold(), node_code };
    let layout = terms.layout(&params);

    abb.net().meter().stage("inputs");
    let seeds: Vec<_> = sids.iter().map(|_| Seed(os_random())).collect();
    let expand = |(seed, sid): (&Seed, _)| {
        let mut input = seed.expand(key, sid, 0..layout.node_pads.end);
        cheat::point_words("signer's masks", input.words_mut());
        input
    };
    let own = session.is_signer().then(|| seeds.iter().zip(sids).map(expand).collect());
    let started = prover::start(abb, key, &session, layout.node_pads.end, own)?;

    // The proof a will be opened as a + p. Multiplying the MAC keys by p now makes the MACs of a
    // linear, so that no product is left to verify after the commitment has been opened.
    abb.net().meter().stage("outputs");
    let p = abb.random(DEGREE * sids.len(), 128)?;
    let deltas: Vec<_> = started.inputs.iter().flatten().map(|input| input.select_rows(0..DEGREE)).collect();
    let width = DEGREE * signers.len();
    let p_per_signer = p.select_rows((0..width * sids.len()).map(|row| row / width * DEGREE + row % DEGREE));
    let products = abb.gf128_mul(&Shared::stack(&deltas.iter().collect::<Vec<_>>()), &p_per_signer)?;

    let proved = prover::prove(abb, key, &session, &started)?;

    abb.net().meter().stage("outputs");
    let a = Shared::stack(&proved.iter().map(|proved| &proved.a).collect::<Vec<_>>());
    let masked_a = abb.open(&[&(a ^ &p)])?[0].to_elements();
    let mut outputs = Vec::new();
    for (i, (proved, inputs)) in proved.iter().zip(&started.inputs).enumerate() {
        let products = products.select_rows(width * i..width * (i + 1));
        let tickets = ticket_coefficients(&proved.a, &masked_a.as_chunks().0[i], &products, inputs);
        let nodes = proved.nodes.map(|plane| node_code.encode(&params, plane));
        for (secret, rows) in [(&tickets, &layout.ticket_pads), (&nodes, &layout.node_pads)] {
            let pads: Vec<_> = inputs.iter().map(|input| input.select_rows(rows.clone())).collect();
            outputs.push(terms.sharing().deal(secret, &pads));
        }
    }
    let opened = abb.open(&outputs.iter().collect::<Vec<_>>())?;

    if session.is_signer() {
        abb.net().meter().stage("store");
        // Moving the seeds out of their vector would leave them in it unwiped.
        let records = seeds.iter().zip(&proved).map(|(seed, proved)| {
            let Public { sid, chall2, .. } = proved.public;
            (sid, Record { terms, seed: Seed(seed.0), chall2 }.to_bytes(&sid))
        });
        store.insert(&records.collect::<Vec<_>>())?;
    }
    let presignatures = proved.into_iter().enumerate().map(|(i, proved)| Presignature {
        public: proved.public,
        terms,
        shared_tickets: opened[2 * i].to_elements(),
        shared_nodes: opened[2 * i + 1].to_elements(),
    });
    Ok(presignatures.collect())
}

/// Shows one signer that a quorum has consented to a message: the proof, and that signer's MAC of
/// the proof and the message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ticket {
    a: Coefficients,
    mac: Gf128,
}

impl Ticket {
    /// The length of the encoding.
    pub const BYTES: usize = 16 * (DEGREE + 1);

    /// The encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        [encode(&self.a), encode(&[self.mac])].concat()
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        let mut reader = Reader::new(bytes);
        let ticket = Self { a: reader.element_array()?, mac: reader.element()? };
        reader.finish().map(|()| ticket)
    }
}

/// The signers that presignature `sid` was made for, from this signer's own record.
pub fn pool(key: &KeyShare, store: &dyn Store, sid: Sid) -> Result<PartySet> {
    guarded(|| Record::load(key, store, sid).map(|record| record.terms.signers))
}

/// Round 1: consents to the message and durably binds the presignature to it, whether or not a
/// signature comes of it. It can be repeated for the same message only.
///
/// The caller must first have checked `order` under its [rule against reuse](self#no-reuse).
pub fn round1(key: &KeyShare, store: &dyn Store, order: &Order) -> Result<Share> {
    guarded(|| round1_inner(key, store, order))
}

fn round1_inner(key: &KeyShare, store: &dyn Store, order: &Order) -> Result<Share> {
    let &Order { sid, quorum, message } = order;
    let (Record { terms, ref seed, .. }, mu) = (Record::load(key, store, sid)?, key.public_key().mu(message));
    terms.sharing().check(quorum)?;
    if !quorum.contains(key.me()) {
        return Err(Error::Refused("this signer is not in the quorum"));
    }
    store.bind(sid, mu)?;

    let mut pads = seed.expand(key, &sid, terms.layout(&key.public_key().scheme.params).ticket_pads);
    let (mut elements, weight) = (pads.to_elements(), weight(quorum, key.me()));
    let mut values = evaluate(&elements, &mu);
    ct::wipe(pads.words_mut());
    ct::wipe(&mut elements);
    values.iter_mut().for_each(|value| *value = weight * *value);

    // These masks cancel only if the whole quorum answers for this quorum and this message. Without
    // them, corrupt signers outside the quorum could stand in for honest ones inside it.
    for other in quorum.iter().filter(|&other| other != key.me()) {
        let mut mask = key.pair_prf(other, &[&sid, &quorum.to_bytes(), &mu]);
        values.iter_mut().for_each(|value| *value ^= Gf128::from_bytes(mask.bytes()));
    }
    cheat::point_elements("round 1", &mut values);
    Ok(Share { party: key.me, values })
}

/// Round 2: releases this signer's share of the tree's opening. It changes no state, can be repeated,
/// and does not require this signer to have taken part in round 1.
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
    let (record, mu) = (Record::load(key, store, sid)?, key.public_key().mu(message));
    let mac_key = take_rows(record.seed.expand(key, &sid, 0..MAC_KEY));
    let authentic = ticket.mac == mac(&mac_key, &ticket.a, &mu);
    ensure(authentic, "the MAC of the ticket")?;

    // The signer finds the counter itself: whoever picks it can steer which leaves stay hidden.
    let challenge = Challenge::find(key.public_key(), &record.chall2, ticket.a, &mu)?;
    let params = &key.public_key().scheme.params;
    let first = record.terms.layout(params).node_pads.start;
    let mut values = record.terms.node_code.release(params, challenge.chall3, |rows| {
        let mut pads = record.seed.expand(key, &sid, rows.into_iter().map(|row| first + row));
        let elements = pads.to_elements();
        ct::wipe(pads.words_mut());
        elements
    });
    cheat::point_elements("round 2", &mut values);
    Ok((Share { party: key.me, values }, challenge))
}

impl Presignature {
    /// Its name in the signers' stores.
    pub fn sid(&self) -> Sid {
        self.public.sid
    }

    /// Its pool: the only parties that can help to complete it.
    pub fn signers(&self) -> PartySet {
        self.terms.signers
    }

    /// From the [`round1`] shares of a whole quorum, the ticket of each signer of the pool, in order of
    /// identity. A wrong share gives wrong tickets, which signers reject.
    pub fn tickets(&self, key: &PublicKey, message: &[u8], shares: &[Share]) -> Result<Vec<Ticket>> {
        let mu = key.mu(message);
        let values = self.terms.sharing().recover(
            &self.shared_tickets,
            |shared| evaluate(shared, &mu),
            shares,
            true,
        )?;
        let (&a, macs) = values.split_first_chunk().ok_or(MALFORMED)?;
        Ok(macs.iter().map(|&mac| Ticket { a, mac }).collect())
    }

    /// From any right ticket and the [`round2`] shares of at least `t` signers, the verified signature.
    pub fn combine(
        &self,
        key: &PublicKey,
        message: &[u8],
        ticket: &Ticket,
        shares: &[Share],
    ) -> Result<Vec<u8>> {
        let challenge = Challenge::find(key, &self.public.chall2, ticket.a, &key.mu(message))?;
        self.assemble(key, message, challenge, shares)
    }

    fn assemble(
        &self,
        key: &PublicKey,
        message: &[u8],
        challenge: Challenge,
        shares: &[Share],
    ) -> Result<Vec<u8>> {
        check_variant(key)?;
        let params = &key.scheme.params;
        self.public.check(params)?;
        let Challenge { a, ctr, chall3 } = challenge;
        let code = self.terms.node_code;
        let release = |shared: &[Gf128]| {
            code.release(params, chall3, |rows| rows.iter().map(|&row| shared[row]).collect())
        };
        let released = self.terms.sharing().recover(&self.shared_nodes, release, shares, false)?;
        let mu = key.mu(message);
        let nodes = code.recover(params, chall3, &self.public.iv(key, &mu), released);
        let signature = self.public.complete(key, &mu, a, ctr, chall3, nodes);
        ensure(key.verify(message, &signature), "verification of the combined signature")?;
        Ok(signature)
    }

    /// The encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        [
            self.public.to_bytes(),
            self.terms.to_bytes(),
            encode(&self.shared_tickets),
            encode(&self.shared_nodes),
        ]
        .concat()
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    pub fn from_bytes(key: &PublicKey, bytes: &[u8]) -> Result<Self> {
        let mut reader = Reader::new(bytes);
        let (public, terms) = (Public::read(&mut reader, &key.scheme.params)?, Terms::read(&mut reader)?);
        let layout = terms.layout(&key.scheme.params);
        let shared_tickets = reader.elements(terms.sharing().corrected() * layout.ticket_pads.len())?;
        let shared_nodes = reader.elements(terms.sharing().corrected() * layout.node_pads.len())?;
        reader.finish().map(|()| Self { public, terms, shared_tickets, shared_nodes })
    }
}

/// What a signer has decided to sign, and with whom. None of it may be taken from a [`Presignature`],
/// because whoever stores that could then get around the signers' [rule against reuse](self#no-reuse).
#[derive(Clone, Copy, Debug)]
pub struct Order<'a> {
    /// The presignature to use.
    pub sid: Sid,
    /// The signers that answer round 1, this one among them.
    pub quorum: PartySet,
    /// The message.
    pub message: &'a [u8],
}

/// Runs both rounds over `net`, which connects the parties `on_net`, and returns the verified
/// signature. Only the members of the quorum call this.
///
/// The signer's secrets stay in `store`, so that a failed attempt can be repeated. The caller should
/// erase them once it has no more use for the presignature.
pub fn sign(
    net: &mut Net,
    on_net: PartySet,
    key: &KeyShare,
    store: &dyn Store,
    presignature: &Presignature,
    order: &Order,
) -> Result<Vec<u8>> {
    guarded_deep(|| sign_inner(net, on_net, key, store, presignature, order))
}

fn sign_inner(
    net: &mut Net,
    on_net: PartySet,
    key: &KeyShare,
    store: &dyn Store,
    presignature: &Presignature,
    order: &Order,
) -> Result<Vec<u8>> {
    let &Order { sid, quorum, message } = order;
    if on_net.len() != net.parties()
        || on_net.position(key.me()) != Some(net.me())
        || !quorum.is_subset(on_net)
    {
        return Err(Error::Refused("the channels do not connect this signer to the others"));
    }
    let position = presignature.signers().position(key.me()).filter(|_| presignature.sid() == sid);
    let position = position.ok_or(Error::Refused("the public part belongs to another presignature"))?;
    let exchange = |net: &mut Net, share: Share| -> Result<Vec<Share>> {
        let shares = session::exchange(net, quorum.positions_in(on_net), &share.to_bytes())?;
        quorum.iter().zip(shares).map(|(party, bytes)| Share::from_bytes(party, &bytes)).collect()
    };

    net.meter().stage("store");
    let share = round1(key, store, order)?;
    net.meter().stage("sign");
    let tickets = presignature.tickets(key.public_key(), message, &exchange(net, share)?)?;
    let (share, challenge) = respond(key, store, sid, message, &tickets[position])?;
    let shares = exchange(net, share)?;
    net.meter().stage("combine");
    presignature.assemble(key.public_key(), message, challenge, &shares)
}

/// A signer's input starts with its MAC key: `delta` for the proof, `delta` for the digest, `beta`.
const MAC_KEY: usize = DEGREE + 3;

/// The other rows of a signer's input.
struct Layout {
    /// `s`: a pad for each of the [`ticket_coefficients`].
    ticket_pads: Range<usize>,
    /// A pad for each element of the encoded tree.
    node_pads: Range<usize>,
}

/// The proof, and then each signer's MAC as its coefficients of 1, `mu_0` and `mu_1`. `masked_a` is
/// `a + p`, and `products` holds each signer's `delta` times `p`.
fn ticket_coefficients(a: &Shared, masked_a: &Coefficients, products: &Shared, inputs: &[Shared]) -> Shared {
    Shared::combine(&[a, products].into_iter().chain(inputs).collect::<Vec<_>>(), |planes| {
        let mut coefficients = planes[0].to_elements();
        for (products, input) in planes[1].to_elements().chunks(DEGREE).zip(&planes[2..]) {
            let [delta @ .., on_mu0, on_mu1, beta] = take_rows::<MAC_KEY>(input.select_rows(0..MAC_KEY));
            let constant = products.iter().fold(beta ^ Gf128::dot(&delta, masked_a), |sum, &term| sum ^ term);
            coefficients.extend([constant, on_mu0, on_mu1]);
        }
        BitMatrix::from_elements(&coefficients)
    })
}

/// The value at `mu` of anything that is laid out like the [`ticket_coefficients`].
fn evaluate(coefficients: &[Gf128], mu: &Digest) -> Vec<Gf128> {
    let (a, macs) = coefficients.split_at(DEGREE);
    let macs = macs
        .as_chunks::<3>()
        .0
        .iter()
        .map(|[constant, on_mu @ ..]| *constant ^ Gf128::dot(on_mu, &halves(mu)));
    a.iter().copied().chain(macs).collect()
}

fn halves(mu: &Digest) -> [Gf128; 2] {
    [0, 1].map(|half| Gf128::from_bytes(mu.as_chunks().0[half]))
}

/// `beta + <delta, (a, mu)>`. Without `mu`, one ticket would open the tree for every message.
fn mac(&[delta @ .., on_mu0, on_mu1, beta]: &[Gf128; MAC_KEY], a: &Coefficients, mu: &Digest) -> Gf128 {
    beta ^ Gf128::dot(&delta, a) ^ Gf128::dot(&[on_mu0, on_mu1], &halves(mu))
}

/// A signer's only secret for one presignature (kappa).
struct Seed([u8; 32]);

impl Seed {
    /// The given rows of the signer's input. One hash gives eight consecutive rows.
    fn expand(&self, key: &KeyShare, sid: &Sid, rows: impl ExactSizeIterator<Item = usize>) -> BitMatrix {
        let mut input =
            SecretBytes([&[0; 4][..], &self.0, &key.public_key().label(), sid, &[key.me()]].concat());
        let mut out = BitMatrix::zero(rows.len(), 128);
        let (mut current, mut block) = (None, [[0; 16]; 8]);
        for (i, row) in rows.enumerate() {
            let index = (row / 8) as u32;
            if current.replace(index) != Some(index) {
                input.0[..4].copy_from_slice(&index.to_le_bytes());
                tagged_hash("tfaest seed PRF", &[&input]).fill(block.as_flattened_mut());
            }
            bits::bytes_mut(out.row_mut(i)).copy_from_slice(&block[row % 8]);
        }
        out
    }
}

impl Drop for Seed {
    fn drop(&mut self) {
        ct::wipe(&mut self.0);
    }
}

/// What a signer stores for one presignature.
struct Record {
    terms: Terms,
    seed: Seed,
    chall2: Chall2,
}

impl Record {
    /// Round 2 can be repeated, so it must always give the same answer. Other sources or an altered
    /// `chall2` could lead to another, and a second opening of the tree reveals the key.
    fn checksum(sources: &str, sid: &Sid, body: &[u8]) -> [u8; 16] {
        tagged_hash("threshold-faest record", &[sources.as_bytes(), sid, body]).bytes()
    }

    fn to_bytes(&self, sid: &Sid) -> SecretBytes {
        let body = SecretBytes([&self.terms.to_bytes()[..], &self.seed.0, &self.chall2].concat());
        SecretBytes([&body[..], &Self::checksum(SOURCE_CHECKSUM, sid, &body)].concat())
    }

    fn load(key: &KeyShare, store: &dyn Store, sid: Sid) -> Result<Self> {
        check_variant(key.public_key())?;
        check_store(store, key)?;
        let bytes = store.read(sid)?;
        let (body, checksum) = bytes.split_last_chunk::<16>().ok_or(MALFORMED)?;
        if !ct::eq(checksum, &Self::checksum(SOURCE_CHECKSUM, &sid, body)) {
            return Err(Error::Refused("the presignature is damaged or was made by other source code"));
        }
        let mut reader = Reader::new(body);
        let record =
            Self { terms: Terms::read(&mut reader)?, seed: Seed(reader.array()?), chall2: reader.array()? };
        if !record.terms.signers.is_subset(key.holders()) || record.terms.threshold != key.threshold() {
            return Err(MALFORMED);
        }
        reader.finish().map(|()| record)
    }
}

/// The proof and the last challenge, which anyone can work out after round 1.
struct Challenge {
    a: Coefficients,
    ctr: u32,
    chall3: Chall3,
}

impl Challenge {
    fn find(key: &PublicKey, chall2: &Chall2, a: Coefficients, mu: &Digest) -> Result<Self> {
        let found = LastHash::new(Variant::Prime, chall2, &a, mu).grind(&key.scheme.params);
        found.map(|(ctr, chall3)| Self { a, ctr, chall3 }).ok_or(Error::Abort("no counter is valid"))
    }
}

fn check_variant(key: &PublicKey) -> Result<()> {
    match key.scheme.variant {
        Variant::Prime => Ok(()),
        Variant::V3 => Err(Error::Refused("a FAEST v3 key has no presignatures")),
    }
}

#[cfg(test)]
mod tests;
