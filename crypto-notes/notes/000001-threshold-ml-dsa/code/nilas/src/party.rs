//! A party's steps. Key generation: [Offer::new], [Offer::open], [Opened::finish]. Signing: commit,
//! [Signer::reveal], [Signer::answer].
//!
//! The secrets of a run live in these values, behind pointers so that a move copies none of them, and are wiped as a
//! best effort. The caller never stores, copies or restores a value.
use crate::certificate::{Identity, Terms, VOUCH, statement};
use crate::challenge::{Challenge, key_hash, message_hash};
use crate::commit::{
    DRAW_NONCE, DRAW_SHARE, KEY, NONCE, SHARE, SPIN, TURN, digest_at, key_id, open_sum, open_sum_bits,
    opening_from, pad_bits, pad_mod_q, salt_from, spins, turns,
};
use crate::hash::g;
use crate::ledger::Ledger;
use crate::list::{Group, place_of};
use crate::suite::SET;
use crate::vector::{
    K, L, Q_BITS, ShortL, VecK, add_rotated, add_rotated_bits, below_q, dec_vector, enc_vector, get_vector,
    image, packed_len, put_polys, put_response, rotate_short,
};
use crate::{Abort, Digest, Opening, PK_LEN, Salt, Seed, draw};
use mldsa::ring::challenge_times;
use mldsa::sign::split_public;
use mldsa::{Poly, SignedPoly};
use zeroize::Zeroize;

/// Bytes of stack that are cleared after a step that handles secrets.
const STACK: usize = 131072;

/// The secret part of a share: s1, and the key that keeps nonces secret and apart if the source of randomness fails
/// after the Offer.
struct Secret {
    s1: ShortL,
    hedge: [u8; 64],
}

impl Drop for Secret {
    fn drop(&mut self) {
        self.s1.zeroize();
        self.hedge.zeroize();
    }
}

/// The opening of a commitment that is not yet shown. Who reads it early can cancel the committed value.
struct Hidden(Opening);

impl Drop for Hidden {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// A share whose public part is committed and not yet opened.
pub struct Offer {
    list: Digest,
    rho: [u8; 32],
    party: u8,
    secret: Box<Secret>,
    opening: Box<Hidden>,
    digest: Digest,
}

/// An opened share, tied to one signer set.
struct Share {
    list: Digest,
    rho: [u8; 32],
    signers: Vec<u8>,
    place: usize,
    kid: Digest,
    /// s1 is held after its rotation.
    secret: Box<Secret>,
    made: u32,
}

/// A share after Open, with what the party fixed before it opened.
pub struct Opened {
    share: Share,
    digests: Vec<u8>,
    sum: VecK,
    terms: Terms,
}

/// The string for which the party vouches. [Opened::finish] makes it, and [Statement::load] reads it in another process.
pub struct Statement {
    party: u8,
    bytes: Vec<u8>,
}

/// A share of a finished key.
pub struct Signer {
    share: Share,
    tr: [u8; 64],
    revealed: u32,
    answered: u32,
    ledger: Ledger,
}

/// The first part of a nonce.
struct Mask(ShortL);

impl Drop for Mask {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// A committed nonce.
pub struct Nonce {
    kid: Digest,
    place: usize,
    y: Box<Mask>,
    opening: Box<Hidden>,
    digest: Digest,
}

/// A nonce that is bound to one message and one list of commitments.
pub struct Bound {
    kid: Digest,
    place: usize,
    y: Box<Mask>,
    mu: [u8; 64],
    salt: Salt,
    digests: Vec<u8>,
    sum: VecK,
}

/// The terms in a request of Open, for the application to approve.
pub fn terms_of(request: &[u8]) -> Result<Terms, Abort> {
    let (terms, _) = Terms::decode(request, 0)?;
    Ok(terms)
}

/// The signer set in a request of Open, for an application that cares who shares the key.
pub fn signers_of(group: &Group, request: &[u8]) -> Result<Vec<u8>, Abort> {
    let (_, end) = Terms::decode(request, 0)?;
    if request.len() - end < group.list.t {
        return Err(Abort::Malformed);
    }
    Ok(request[end..end + group.list.t].to_vec())
}

/// The context and the message in a request of Reveal, for the application to approve.
pub fn message_of(group: &Group, request: &[u8]) -> Result<(Vec<u8>, Vec<u8>), Abort> {
    let at = 32 + 64 * group.list.t + packed_len(K, group.row.w_bits);
    if request.len() <= at || request.len() - at - 1 < request[at] as usize {
        return Err(Abort::Malformed);
    }
    let end = at + 1 + request[at] as usize;
    Ok((request[at + 1..end].to_vec(), request[end..].to_vec()))
}

impl Offer {
    /// Offer: draws a share and commits to its public part. The reply is the digest and the padded vector. lasting
    /// is a secret that the party keeps beside its identity key and draws apart from it. It protects the share if the
    /// seed can be predicted. Nothing protects it if the seed repeats under one list.
    pub fn new(group: &Group, party: u8, seed: &Seed, lasting: &Seed) -> Result<(Offer, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if party == 0 || party as usize > group.list.n {
                return Err(Abort::SignerSet);
            }
            // The room is taken at once, so that no copy of the seed stays behind in freed memory.
            let mut input = Vec::with_capacity(193);
            input.extend_from_slice(seed);
            input.extend_from_slice(lasting);
            input.extend_from_slice(&group.list.hash);
            input.push(party);
            let first = draw::length(&group.row.s1, L);
            let mut bytes = g(&DRAW_SHARE, &input, 112 + first + draw::length(&group.row.s2, K));
            let opening = Box::new(Hidden(opening_from(&bytes, 0)));
            let mut secret = Box::new(Secret { s1: [[0; 256]; L], hedge: [0; 64] });
            secret.hedge.copy_from_slice(&bytes[48..112]);
            let mut s2 = [[0; 256]; K];
            draw::vector(&bytes, 112, &group.row.s1, &mut secret.s1, L);
            draw::vector(&bytes, 112 + first, &group.row.s2, &mut s2, K);
            input.zeroize();
            bytes.zeroize();
            let mut t = image(&group.basis.a, &secret.s1, &s2);
            let (digest, mut body) = pad_mod_q(&SHARE, &group.list.hash, party, &opening.0);
            add_rotated(&mut body, &t, 0);
            s2.zeroize();
            t.zeroize();
            // The reply takes its room at once too, so that a caller can wipe one that does not leave.
            let mut reply = Vec::with_capacity(64 + packed_len(K, Q_BITS));
            reply.extend_from_slice(&digest);
            put_polys(&mut reply, &body, K, Q_BITS);
            Ok((
                Offer {
                    list: group.list.hash,
                    rho: group.basis.rho,
                    party,
                    secret,
                    opening,
                    digest: ct::open(digest),
                },
                reply,
            ))
        })
    }

    /// Open: fixes the signer set, all digests and the sum, and then shows the opening. Passing terms approves them,
    /// and they must be those of the request.
    pub fn open(self, group: &Group, request: &[u8], terms: &Terms) -> Result<(Opened, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if group.list.hash != self.list || group.basis.rho != self.rho {
                return Err(Abort::List);
            }
            let (asked, end) = Terms::decode(request, 0)?;
            if asked != *terms {
                return Err(Abort::Disagreement);
            }
            let request = &request[end..];
            let t = group.list.t;
            if request.len() != 65 * t + 32 + packed_len(K, Q_BITS) {
                return Err(Abort::Malformed);
            }
            let signers = &request[..t];
            let digests = &request[t..65 * t];
            let salt = salt_from(request, 65 * t);
            let sum = get_vector(request, 65 * t + 32, Q_BITS);
            if !below_q(&sum, K) {
                return Err(Abort::Malformed);
            }
            let place = match place_of(signers, self.party) {
                Some(place) if group.list.rising(signers) => place,
                _ => return Err(Abort::SignerSet),
            };
            if !digest_at(digests, 64 * place, &self.digest) {
                return Err(Abort::OwnCommitment);
            }
            if !terms.fit(&group.list) {
                return Err(Abort::Terms);
            }
            let kid = key_id(&KEY, &group.list.hash, signers, digests, &salt, &terms.encode());
            let turn = turns(&TURN, &kid, t)[place];
            let mut secret = self.secret;
            for i in 0..L {
                secret.s1[i] = rotate_short(&secret.s1[i], turn);
            }
            let share = Share {
                list: self.list,
                rho: self.rho,
                signers: signers.to_vec(),
                place,
                kid,
                secret,
                made: 0,
            };
            let opened = Opened { share, digests: digests.to_vec(), sum, terms: terms.clone() };
            Ok((opened, self.opening.0.to_vec()))
        })
    }
}

/// Commit: draws a nonce and commits to its image, rounded. The reply is the digest and the padded vector.
fn commit(share: &mut Share, group: &Group, seed: &Seed) -> Result<(Nonce, Vec<u8>), Abort> {
    ct::wiped!(STACK, {
        if group.list.hash != share.list || group.basis.rho != share.rho {
            return Err(Abort::List);
        }
        let row = &group.row;
        if share.made >= row.cap {
            return Err(Abort::Budget);
        }
        let mut input = Vec::with_capacity(196);
        input.extend_from_slice(seed);
        input.extend_from_slice(&share.secret.hedge);
        input.extend_from_slice(&share.kid);
        input.extend_from_slice(&share.made.to_le_bytes());
        share.made += 1;
        let first = draw::length(&row.y1, L);
        let mut bytes = g(&DRAW_NONCE, &input, 48 + first + draw::length(&row.y2, K));
        let opening = Box::new(Hidden(opening_from(&bytes, 0)));
        let mut y = Box::new(Mask([[0; 256]; L]));
        let mut y2 = [[0; 256]; K];
        draw::vector(&bytes, 48, &row.y1, &mut y.0, L);
        draw::vector(&bytes, 48 + first, &row.y2, &mut y2, K);
        input.zeroize();
        bytes.zeroize();
        let mut w = image(&group.basis.a, &y.0, &y2);
        let mut rounded = enc_vector(&w, row.w_bits);
        let (digest, mut body) =
            pad_bits(&NONCE, &share.kid, share.signers[share.place], &opening.0, row.w_bits);
        add_rotated_bits(&mut body, &rounded, 0, row.w_bits);
        y2.zeroize();
        w.zeroize();
        rounded.zeroize();
        let mut reply = Vec::with_capacity(64 + packed_len(K, row.w_bits));
        reply.extend_from_slice(&digest);
        put_polys(&mut reply, &body, K, row.w_bits);
        Ok((Nonce { kid: share.kid, place: share.place, y, opening, digest: ct::open(digest) }, reply))
    })
}

impl Opened {
    /// The name kid of the key. A host files the run and its approvals under list, party and this name.
    pub fn kid(&self) -> &Digest {
        &self.share.kid
    }

    /// Commit, before the key is finished.
    pub fn commit(&mut self, group: &Group, seed: &Seed) -> Result<(Nonce, Vec<u8>), Abort> {
        commit(&mut self.share, group, seed)
    }

    /// Tests one opening ahead of Finish, for parties that send openings to each other, as beside a chain. False may
    /// come from a wrong group or place too.
    pub fn accepts(&self, group: &Group, place: usize, opening: &[u8]) -> bool {
        if place >= self.share.signers.len() || opening.len() != 48 {
            return false;
        }
        let (digest, _) = pad_mod_q(&SHARE, &group.list.hash, self.share.signers[place], opening);
        digest_at(&self.digests, 64 * place, &digest)
    }

    /// Finish: tests all openings, forms the key and gives the statement to vouch for.
    pub fn finish(self, group: &Group, request: &[u8]) -> Result<(Signer, Statement), Abort> {
        let share = self.share;
        if group.list.hash != share.list || group.basis.rho != share.rho {
            return Err(Abort::List);
        }
        let t = share.signers.len();
        if request.len() != 48 * t {
            return Err(Abort::Malformed);
        }
        let r = turns(&TURN, &share.kid, t);
        let opened =
            open_sum(&SHARE, &group.list.hash, &share.signers, &self.digests, request, &r, &self.sum);
        let mut key = match opened {
            Some(key) => key,
            None => return Err(Abort::Opening),
        };
        let mut pk = vec![0; PK_LEN];
        split_public(SET, &group.basis.rho, &mut key, &mut pk);
        let bytes = statement(&group.list, &share.signers, &pk, &self.terms);
        let party = share.signers[share.place];
        let signer = Signer { share, tr: key_hash(&pk), revealed: 0, answered: 0, ledger: Ledger::empty() };
        Ok((signer, Statement { party, bytes }))
    }
}

impl Statement {
    /// The string, for the process that holds the identity key, where [Statement::load] reads it.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Reads the string of a run of this party, in a process that holds the identity key and no run. It tests the form
    /// alone: list, matrix seed, lengths, a signer set that holds the party, and terms. Whoever passes bytes to it
    /// picks the key of the vouch. So they must come from the party's own runs, on a link on which nobody else can
    /// write, also after a read of a run.
    pub fn load(group: &Group, party: u8, bytes: &[u8]) -> Result<Statement, Abort> {
        let t = group.list.t;
        let (terms, end) = Terms::decode(bytes, 65 + t + PK_LEN)?;
        if end != bytes.len() || bytes[64] as usize != t {
            return Err(Abort::Malformed);
        }
        if !digest_at(bytes, 0, &group.list.hash) || salt_from(bytes, 65 + t) != group.basis.rho {
            return Err(Abort::List);
        }
        let signers = &bytes[65..65 + t];
        if place_of(signers, party).is_none() || !group.list.rising(signers) {
            return Err(Abort::SignerSet);
        }
        if !terms.fit(&group.list) {
            return Err(Abort::Terms);
        }
        Ok(Statement { party, bytes: bytes.to_vec() })
    }

    /// The vouch, under the identity key that the list holds for this party. rnd is 32 fresh bytes.
    pub fn vouch(&self, group: &Group, identity: &Identity, rnd: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        if !digest_at(&self.bytes, 0, &group.list.hash) {
            return Err(Abort::List);
        }
        if *group.list.key(self.party) != *identity.public_key() {
            return Err(Abort::Identity);
        }
        identity.sign_any(&VOUCH, &self.bytes, rnd)
    }
}

impl Bound {
    /// Tests one opening ahead of Answer, for parties that send openings to each other, as beside a chain. False may
    /// come from a wrong signer or place too.
    pub fn accepts(&self, group: &Group, signer: &Signer, place: usize, opening: &[u8]) -> bool {
        if place >= signer.share.signers.len() || 64 * place >= self.digests.len() || opening.len() != 48 {
            return false;
        }
        let (digest, _) = pad_bits(&NONCE, &self.kid, signer.share.signers[place], opening, group.row.w_bits);
        digest_at(&self.digests, 64 * place, &digest)
    }
}

/// X^g y + c s over the integers.
#[inline(never)]
fn response(y: &SignedPoly, g: u16, c: &Poly, s: &SignedPoly) -> SignedPoly {
    let mut z = rotate_short(y, g);
    let mut cs = challenge_times(c, s);
    for j in 0..256 {
        z[j] = z[j].wrapping_add(cs[j]);
    }
    cs.zeroize();
    z
}

impl Signer {
    /// The name kid of the key. A host files the run and its approvals under list, party and this name.
    pub fn kid(&self) -> &Digest {
        &self.share.kid
    }

    /// Whether a nonce with this key identifier and place was made by this signer.
    fn owns(&self, kid: &Digest, place: usize) -> bool {
        digest_at(kid, 0, &self.share.kid) && place == self.share.place
    }

    /// Commit, for a later session. Several nonces may be open at once.
    pub fn commit(&mut self, group: &Group, seed: &Seed) -> Result<(Nonce, Vec<u8>), Abort> {
        commit(&mut self.share, group, seed)
    }

    /// Reveal: binds the nonce to the message, all digests and the sum, and then shows its opening. Passing the
    /// context and the message approves them, and they must be those of the request.
    pub fn reveal(
        &mut self,
        group: &Group,
        nonce: Nonce,
        request: &[u8],
        ctx: &[u8],
        message: &[u8],
    ) -> Result<(Bound, Vec<u8>), Abort> {
        if group.list.hash != self.share.list || group.basis.rho != self.share.rho {
            return Err(Abort::List);
        }
        let t = self.share.signers.len();
        let (asked_ctx, asked) = message_of(group, request)?;
        if *asked_ctx != *ctx || *asked != *message {
            return Err(Abort::Disagreement);
        }
        let digests = &request[32..32 + 64 * t];
        if !self.owns(&nonce.kid, nonce.place) || !digest_at(digests, 64 * nonce.place, &nonce.digest) {
            return Err(Abort::OwnCommitment);
        }
        // Commit already keeps this bound. It stands here as well, so that the step is safe when read alone.
        if self.revealed >= group.row.cap {
            return Err(Abort::Budget);
        }
        let mu = match message_hash(&self.tr, ctx, message) {
            Some(mu) => mu,
            None => return Err(Abort::Malformed),
        };
        self.revealed += 1;
        let sum = get_vector(request, 32 + 64 * t, group.row.w_bits);
        let salt = salt_from(request, 0);
        let bound = Bound {
            kid: nonce.kid,
            place: nonce.place,
            y: nonce.y,
            mu,
            salt,
            digests: digests.to_vec(),
            sum,
        };
        Ok((bound, nonce.opening.0.to_vec()))
    }

    /// Answer: tests all openings, derives the challenge and responds if the challenge fits the budget. The nonce is
    /// gone in every case, and a session with no response stays charged at the worst case.
    pub fn answer(&mut self, group: &Group, bound: Bound, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let row = &group.row;
            let share = &self.share;
            if group.list.hash != share.list || group.basis.rho != share.rho {
                return Err(Abort::List);
            }
            let t = share.signers.len();
            if request.len() != 48 * t {
                return Err(Abort::Malformed);
            }
            if !self.owns(&bound.kid, bound.place) || self.answered >= self.revealed {
                return Err(Abort::OwnCommitment);
            }
            let g = spins(&SPIN, &share.kid, &bound.mu, &bound.salt, &bound.digests);
            let opened = open_sum_bits(
                &NONCE,
                &share.kid,
                &share.signers,
                &bound.digests,
                request,
                &g,
                &bound.sum,
                row.w_bits,
            );
            let w = match opened {
                Some(x) => dec_vector(&x, row.w_bits),
                None => return Err(Abort::Opening),
            };
            let challenge = Challenge::new(&w, &group.basis.column, row.radius, &bound.mu);
            if !self.ledger.spend(&challenge.c, self.revealed - self.answered - 1, row.budget) {
                return Err(Abort::Budget);
            }
            self.answered += 1;
            let mut z = [[0; 256]; L];
            for i in 0..L {
                z[i] = response(&bound.y.0[i], g[share.place], &challenge.c, &share.secret.s1[i]);
            }
            let mut reply = Vec::with_capacity(packed_len(L, row.z_bits));
            put_response(&mut reply, &z, row.z_bits);
            Ok(reply)
        })
    }
}
