//! The coordinator. It is not trusted for unforgeability. An honest one names a party that sends a false opening,
//! vouch or response.
//!
//! Key generation: [Opening::new], [Opening::finish], [Key::certificate]. Signing: [Key::reveal],
//! [Session::answer], [Key::combine]. Replies are given in the order of the signer set. They must be authentic and
//! belong to the request, and a party that refused or stayed silent has given none, so the step is not called. A step
//! that gets another group than that of its key refuses and blames nobody. The calls named accepts give false for a
//! wrong group, key or place as for a false reply, so false accuses a party only if these three are right.
use crate::blame::{gap, plausible};
use crate::certificate::{Terms, VOUCH, false_vouch, head, statement};
use crate::challenge::{Challenge, key_hash, message_hash};
use crate::commit::{KEY, NONCE, SHARE, SPIN, TURN, digest_at, key_id, pad_bits, pad_mod_q, spins, turns};
use crate::ledger::{Ledger, WORST};
use crate::list::Group;
pub use crate::suite::RETIRE_BELOW;
use crate::suite::SET;
use crate::vector::{
    K, L, Q_BITS, ShortL, VecK, VecL, add_rotated, add_rotated_bits, below_q, dec_vector, get_response,
    get_vector, negated, packed_len, put_polys,
};
use crate::{Abort, Digest, PK_LEN, SIG_LEN, Salt};
use mldsa::PublicKey;
use mldsa::ring::{add, add_assign, lifted};
use mldsa::sign::split_public;

/// Why the coordinator stopped, and the party to blame, if any.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fault {
    /// The number of the party whose reply is at fault. None means that the coordinator's own input is.
    pub party: Option<u8>,
    /// The test that failed.
    pub why: Abort,
}

fn own(why: Abort) -> Fault {
    Fault { party: None, why }
}

fn blame(party: u8, why: Abort) -> Fault {
    Fault { party: Some(party), why }
}

/// Keeps the first party to blame.
fn first(bad: Option<u8>, good: bool, party: u8) -> Option<u8> {
    if bad.is_none() && !good { Some(party) } else { bad }
}

/// The value, unless a party is to blame.
fn unless<T>(bad: Option<u8>, why: Abort, value: T) -> Result<T, Fault> {
    match bad {
        Some(party) => Err(blame(party, why)),
        None => Ok(value),
    }
}

/// Tests that there is one reply of this length for each signer, and gives their number.
fn lengths(signers: &[u8], replies: &[Vec<u8>], len: usize) -> Result<usize, Fault> {
    if replies.len() != signers.len() {
        return Err(own(Abort::Malformed));
    }
    let mut bad = None;
    for j in 0..signers.len() {
        bad = first(bad, replies[j].len() == len, signers[j]);
    }
    unless(bad, Abort::Malformed, signers.len())
}

/// The first len bytes of each reply, one after the other.
fn joined(replies: &[Vec<u8>], len: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for j in 0..replies.len() {
        out.extend_from_slice(&replies[j][..len]);
    }
    out
}

/// The padded vector of each commitment.
fn padded(commitments: &[Vec<u8>], bits: u32) -> Vec<VecK> {
    let mut out = Vec::new();
    for j in 0..commitments.len() {
        out.push(get_vector(&commitments[j], 64, bits));
    }
    out
}

/// The list and the matrix under which a key is made.
struct Origin {
    list: Digest,
    rho: [u8; 32],
}

impl Origin {
    fn differs(&self, group: &Group) -> bool {
        group.list.hash != self.list || group.basis.rho != self.rho
    }
}

/// A key generation that waits for the openings.
pub struct Opening {
    origin: Origin,
    signers: Vec<u8>,
    terms: Terms,
    kid: Digest,
    digests: Vec<u8>,
    bodies: Vec<VecK>,
}

/// A finished key.
pub struct Key {
    origin: Origin,
    signers: Vec<u8>,
    terms: Terms,
    kid: Digest,
    /// The public shares, after their rotations.
    shares: Vec<VecK>,
    pk: Vec<u8>,
    expanded: PublicKey,
    ledger: Ledger,
}

/// A session that waits for the openings of the nonces.
pub struct Session {
    kid: Digest,
    mu: [u8; 64],
    digests: Vec<u8>,
    bodies: Vec<VecK>,
    spins: Vec<u16>,
    sum: VecK,
}

/// A session that waits for the responses.
pub struct Asked {
    kid: Digest,
    /// The opened commitments, still rounded.
    opened: Vec<VecK>,
    spins: Vec<u16>,
    challenge: Challenge,
}

impl Opening {
    /// From T offers to the request of Open. The salt is fresh.
    pub fn new(
        group: &Group,
        signers: &[u8],
        offers: &[Vec<u8>],
        salt: &Salt,
        terms: &Terms,
    ) -> Result<(Opening, Vec<u8>), Fault> {
        let t = group.list.t;
        if signers.len() != t || !group.list.rising(signers) {
            return Err(own(Abort::SignerSet));
        }
        if !terms.fit(&group.list) {
            return Err(own(Abort::Terms));
        }
        lengths(signers, offers, 64 + packed_len(K, Q_BITS))?;
        let digests = joined(offers, 64);
        let bodies = padded(offers, Q_BITS);
        let kid = key_id(&KEY, &group.list.hash, signers, &digests, salt, &terms.encode());
        let r = turns(&TURN, &kid, t);
        let mut bad = None;
        for j in 0..t {
            bad = first(bad, below_q(&bodies[j], K), signers[j]);
        }
        let mut sum = unless(bad, Abort::Malformed, [[0; 256]; K])?;
        for j in 0..t {
            add_rotated(&mut sum, &bodies[j], r[j]);
        }
        let mut request = terms.encode();
        request.extend_from_slice(signers);
        request.extend_from_slice(&digests);
        request.extend_from_slice(salt);
        put_polys(&mut request, &sum, K, Q_BITS);
        let origin = Origin { list: group.list.hash, rho: group.basis.rho };
        let opening =
            Opening { origin, signers: signers.to_vec(), terms: terms.clone(), kid, digests, bodies };
        Ok((opening, request))
    }

    /// The name kid of the key in the making.
    pub fn kid(&self) -> &Digest {
        &self.kid
    }

    /// Tests one opening on arrival. False covers a wrong group or place too.
    pub fn accepts(&self, group: &Group, place: usize, opening: &[u8]) -> bool {
        if self.origin.differs(group) || place >= self.signers.len() || opening.len() != 48 {
            return false;
        }
        let (digest, _) = pad_mod_q(&SHARE, &group.list.hash, self.signers[place], opening);
        digest_at(&self.digests, 64 * place, &digest)
    }

    /// From the openings to the key and the request of Finish. Signing may start at once.
    pub fn finish(self, group: &Group, openings: &[Vec<u8>]) -> Result<(Key, Vec<u8>), Fault> {
        if self.origin.differs(group) {
            return Err(own(Abort::List));
        }
        let t = lengths(&self.signers, openings, 48)?;
        let r = turns(&TURN, &self.kid, t);
        let mut shares = Vec::new();
        let mut key = [[0; 256]; K];
        let mut bad = None;
        for j in 0..t {
            let (digest, pad) = pad_mod_q(&SHARE, &group.list.hash, self.signers[j], &openings[j]);
            bad = first(bad, digest_at(&self.digests, 64 * j, &digest), self.signers[j]);
            let mut share = [[0; 256]; K];
            add_rotated(&mut share, &self.bodies[j], r[j]);
            add_rotated(&mut share, &pad, negated(r[j]));
            add_rotated(&mut key, &share, 0);
            shares.push(share);
        }
        let mut pk = unless(bad, Abort::Opening, vec![0; PK_LEN])?;
        split_public(SET, &group.basis.rho, &mut key, &mut pk);
        let expanded = match PublicKey::expand(SET, &pk) {
            Some(expanded) => expanded,
            None => return Err(own(Abort::Malformed)),
        };
        let ledger = Ledger::empty();
        let key = Key {
            origin: self.origin,
            signers: self.signers,
            terms: self.terms,
            kid: self.kid,
            shares,
            pk,
            expanded,
            ledger,
        };
        Ok((key, joined(openings, 48)))
    }
}

impl Session {
    /// Tests one opening on arrival. False covers a wrong group, key or place too.
    pub fn accepts(&self, group: &Group, key: &Key, place: usize, opening: &[u8]) -> bool {
        if self.kid != key.kid
            || key.origin.differs(group)
            || place >= key.signers.len()
            || opening.len() != 48
        {
            return false;
        }
        let (digest, _) = pad_bits(&NONCE, &key.kid, key.signers[place], opening, group.row.w_bits);
        digest_at(&self.digests, 64 * place, &digest)
    }

    /// From the openings to the challenge and the request of Answer.
    pub fn answer(self, group: &Group, key: &Key, openings: &[Vec<u8>]) -> Result<(Asked, Vec<u8>), Fault> {
        if key.origin.differs(group) || self.kid != key.kid {
            return Err(own(Abort::List));
        }
        let t = lengths(&key.signers, openings, 48)?;
        let bits = group.row.w_bits;
        let mut opened = self.bodies;
        let mut sum = self.sum;
        let mut bad = None;
        for j in 0..t {
            let (digest, pad) = pad_bits(&NONCE, &key.kid, key.signers[j], &openings[j], bits);
            bad = first(bad, digest_at(&self.digests, 64 * j, &digest), key.signers[j]);
            add_rotated_bits(&mut opened[j], &pad, 256, bits);
            add_rotated_bits(&mut sum, &pad, negated(self.spins[j]), bits);
        }
        let w = unless(bad, Abort::Opening, dec_vector(&sum, bits))?;
        let challenge = Challenge::new(&w, &group.basis.column, group.row.radius, &self.mu);
        Ok((Asked { kid: self.kid, opened, spins: self.spins, challenge }, joined(openings, 48)))
    }
}

fn add_response(sum: &mut VecL, z: &ShortL) {
    for i in 0..L {
        add_assign(&mut sum[i], &lifted(&z[i]));
    }
}

impl Key {
    /// The name kid of the key, which each honest signer that got the same request of Open holds too.
    pub fn kid(&self) -> &Digest {
        &self.kid
    }

    /// The encoded public key.
    pub fn public_key(&self) -> &[u8] {
        &self.pk
    }

    /// Tests one vouch on arrival. False covers a wrong group or place too.
    pub fn accepts_vouch(&self, group: &Group, place: usize, vouch: &[u8]) -> bool {
        if self.origin.differs(group) || place >= self.signers.len() {
            return false;
        }
        let v = statement(&group.list, &self.signers, &self.pk, &self.terms);
        false_vouch(&VOUCH, &group.list, &self.signers[place..place + 1], &v, vouch).is_none()
    }

    /// Runs the public test on one response, on arrival. False covers a wrong group, key or place too.
    pub fn accepts_response(&self, group: &Group, asked: &Asked, place: usize, response: &[u8]) -> bool {
        if asked.kid != self.kid
            || self.origin.differs(group)
            || place >= self.signers.len()
            || response.len() != packed_len(L, group.row.z_bits)
        {
            return false;
        }
        let c = &asked.challenge.c;
        let z = get_response(response, group.row.z_bits);
        let w = dec_vector(&asked.opened[place], group.row.w_bits);
        plausible(&group.row, c, &z, &gap(&group.basis.a, &w, asked.spins[place], c, &self.shares[place], &z))
    }

    /// The certificate, from one vouch of each signer.
    pub fn certificate(&self, group: &Group, vouches: &[Vec<u8>]) -> Result<Vec<u8>, Fault> {
        if self.origin.differs(group) {
            return Err(own(Abort::List));
        }
        let len = group.list.set.sig_len();
        lengths(&self.signers, vouches, len)?;
        let all = joined(vouches, len);
        let v = statement(&group.list, &self.signers, &self.pk, &self.terms);
        if let Some(j) = false_vouch(&VOUCH, &group.list, &self.signers, &v, &all) {
            return Err(blame(self.signers[j], Abort::Vouch));
        }
        let mut out = head(&self.signers, &self.pk, &self.terms);
        out.extend_from_slice(&all);
        Ok(out)
    }

    /// Whether the key should be replaced, as far as the sessions that this coordinator combined show. It never serves
    /// under another group, so there this call gives true and the next two give false.
    pub fn spent(&self, group: &Group) -> bool {
        self.origin.differs(group) || self.ledger.headroom(group.row.budget) < RETIRE_BELOW
    }

    /// Whether a further session fits beside this many open ones, which have passed Reveal and were not combined.
    /// Signers hold back the worst case for each of them, so an honest coordinator asks before it sends a Reveal.
    pub fn room_beside(&self, group: &Group, open: u32) -> bool {
        !self.origin.differs(group)
            && self.ledger.headroom(group.row.budget) as u64 >= WORST * open as u64 + RETIRE_BELOW as u64
    }

    /// Whether the signers will answer on this challenge, beside this many other open sessions. If not, the
    /// coordinator retires the key and blames nobody. Before a further Reveal it asks again, with one more open.
    /// False also covers a wrong group and a session of another key.
    pub fn fits(&self, group: &Group, asked: &Asked, open: u32) -> bool {
        let mut ledger = self.ledger.clone();
        !self.origin.differs(group)
            && asked.kid == self.kid
            && open <= group.row.cap
            && ledger.spend(&asked.challenge.c, open, group.row.budget)
    }

    /// From one nonce commitment of each signer to the request of Reveal. The salt is fresh.
    pub fn reveal(
        &self,
        group: &Group,
        commitments: &[Vec<u8>],
        salt: &Salt,
        ctx: &[u8],
        message: &[u8],
    ) -> Result<(Session, Vec<u8>), Fault> {
        if self.origin.differs(group) {
            return Err(own(Abort::List));
        }
        let bits = group.row.w_bits;
        lengths(&self.signers, commitments, 64 + packed_len(K, bits))?;
        let mu = match message_hash(&key_hash(&self.pk), ctx, message) {
            Some(mu) => mu,
            None => return Err(own(Abort::Malformed)),
        };
        let digests = joined(commitments, 64);
        let bodies = padded(commitments, bits);
        let spins = spins(&SPIN, &self.kid, &mu, salt, &digests);
        let mut sum = [[0; 256]; K];
        for j in 0..bodies.len() {
            add_rotated_bits(&mut sum, &bodies[j], spins[j], bits);
        }
        let mut request = salt.to_vec();
        request.extend_from_slice(&digests);
        put_polys(&mut request, &sum, K, bits);
        request.push(ctx.len() as u8);
        request.extend_from_slice(ctx);
        request.extend_from_slice(message);
        Ok((Session { kid: self.kid, mu, digests, bodies, spins, sum }, request))
    }

    /// The first signer whose response fails the public test.
    fn culprit(&self, group: &Group, asked: &Asked, responses: &[Vec<u8>]) -> Option<u8> {
        let c = &asked.challenge.c;
        let mut bad = None;
        for j in 0..self.signers.len() {
            let z = get_response(&responses[j], group.row.z_bits);
            let w = dec_vector(&asked.opened[j], group.row.w_bits);
            let e = gap(&group.basis.a, &w, asked.spins[j], c, &self.shares[j], &z);
            bad = first(bad, plausible(&group.row, c, &z, &e), self.signers[j]);
        }
        bad
    }

    /// Sums the responses and sets the hints. None means that the session is charged and failed with nobody to blame,
    /// and the key serves on. An error that names no party charges nothing, so the session counts as open for good.
    pub fn combine(
        &mut self,
        group: &Group,
        asked: Asked,
        responses: &[Vec<u8>],
    ) -> Result<Option<Vec<u8>>, Fault> {
        if self.origin.differs(group) || asked.kid != self.kid {
            return Err(own(Abort::List));
        }
        if responses.len() != self.signers.len() {
            return Err(own(Abort::Malformed));
        }
        // Each signer has replied, so the honest ones have charged the challenge, whatever the others sent. The charge
        // cannot fail once fits has passed or an honest signer has answered.
        let charged = self.ledger.spend(&asked.challenge.c, 0, group.row.budget);
        lengths(&self.signers, responses, packed_len(L, group.row.z_bits))?;
        if !charged {
            return Err(own(Abort::Budget));
        }
        let mut z = [[0; 256]; L];
        for j in 0..responses.len() {
            add_response(&mut z, &get_response(&responses[j], group.row.z_bits));
        }
        let kappa = asked.challenge.kappa as usize;
        z[0][kappa] = add(z[0][kappa], 1);
        let mut sig = vec![0; SIG_LEN];
        if self.expanded.assemble(&asked.challenge.c_tilde, &z, &asked.challenge.w1, &mut sig) {
            return Ok(Some(sig));
        }
        match self.culprit(group, &asked, responses) {
            Some(party) => Err(blame(party, Abort::Response)),
            None => Ok(None),
        }
    }
}
