//! A party's three steps of signing. A refusal changes nothing, except that a hold or a charge stays.
use crate::echo::Session;
use crate::lot::Layout;
use crate::shape::{Group, SEED_LEN, STACK, TAG_LEN};
use crate::wire::{equal, index, put_values, seeds_fit};
use crate::{Abort, Digest, Terms, label};
use mldsa::Poly;
use mldsa::ring::{add, multiply_out, ntt, vector_ntt};
use nilas::challenge::{Challenge, key_hash, message_hash};
use nilas::ledger::{Ledger, WORST};
use nilas::vector::{L, get_vector};
use zeroize::Zeroize;

/// How far a nonce has come.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage {
    Fresh,
    Echoed,
    Held,
    /// The challenge is known and charged, and the share of the response has replaced the share of the nonce.
    Charged,
}

/// A party's part of one nonce.
pub struct Nonce {
    stage: Stage,
    share: Vec<u32>,
    openings: Vec<u32>,
    digests: Digest,
    mark: [u8; 32],
    request: Digest,
    mu: [u8; 64],
    sum: Vec<u8>,
}

impl Drop for Nonce {
    fn drop(&mut self) {
        self.share.zeroize();
        self.openings.zeroize();
    }
}

impl Nonce {
    pub(crate) fn new(share: Vec<u32>, openings: Vec<u32>, digests: Digest, mark: [u8; 32]) -> Nonce {
        Nonce {
            stage: Stage::Fresh,
            share,
            openings,
            digests,
            mark,
            request: [0; 64],
            mu: [0; 64],
            sum: Vec::new(),
        }
    }
}

/// A party that holds a share of a key and of its nonces.
pub struct Signer {
    session: Session,
    plan: Digest,
    pk: Vec<u8>,
    tr: [u8; 64],
    share: Vec<Poly>,
    layout: Layout,
    nonces: Vec<Nonce>,
    ledger: Ledger,
}

impl Drop for Signer {
    fn drop(&mut self) {
        self.share.zeroize();
    }
}

/// Adds c times the share of the key, given as transforms, to the share of a nonce.
fn respond(y: &mut [u32], c: &Poly, share: &[Poly]) {
    let mut hat = *c;
    ntt(&mut hat);
    for i in 0..L {
        let mut product = multiply_out(&hat, &share[i]);
        for j in 0..256 {
            y[256 * i + j] = add(y[256 * i + j], product[j]);
        }
        product.zeroize();
    }
}

impl Signer {
    #[inline(never)]
    pub(crate) fn new(
        session: Session,
        plan: Digest,
        pk: Vec<u8>,
        s1: &[u32],
        layout: Layout,
        nonces: Vec<Nonce>,
    ) -> Signer {
        let mut share = vec![[0; 256]; L];
        for i in 0..L {
            share[i].copy_from_slice(&s1[256 * i..256 * i + 256]);
        }
        vector_ntt(&mut share, L);
        let tr = key_hash(&pk);
        Signer { session, plan, pk, tr, share, layout, nonces, ledger: Ledger::empty() }
    }

    /// The encoded public key.
    pub fn public_key(&self) -> &[u8] {
        &self.pk
    }

    /// The name of the group and the plan. A host files the Signer and its approvals under these and the party's number.
    pub fn name(&self) -> (&[u8; 96], &Digest) {
        (&self.session.group, &self.plan)
    }

    /// The terms of the key. The application approves a message only within them.
    pub fn terms(&self) -> &Terms {
        &self.session.terms
    }

    /// The number of nonces.
    pub fn nonces(&self) -> usize {
        self.nonces.len()
    }

    fn stage(&self, v: usize) -> Result<Stage, Abort> {
        if v < self.nonces.len() { Ok(self.nonces[v].stage) } else { Err(Abort::Index) }
    }

    /// Round 1. The request holds the index and the sum of the bodies. To give ctx and message is to approve them
    /// for the index at.
    /// A repeat of the echoed request gets the same tags.
    pub fn echo(
        &mut self,
        group: &Group,
        request: &[u8],
        at: usize,
        ctx: &[u8],
        message: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        self.session.on(group)?;
        let v = index(request)?;
        if request.len() != 4 + group.nonce_body_len() {
            return Err(Abort::Malformed);
        }
        if v != at {
            return Err(Abort::Index);
        }
        let stage = self.stage(v)?;
        if !equal(&label::mark(&request[4..]), &self.nonces[v].mark) {
            return Err(Abort::Sum);
        }
        let mu = match message_hash(&self.tr, ctx, message) {
            Some(mu) => mu,
            None => return Err(Abort::Malformed),
        };
        let digest = label::request(&self.plan, &mu, request);
        if stage == Stage::Fresh {
            self.nonces[v].stage = Stage::Echoed;
            self.nonces[v].request = digest;
            self.nonces[v].mu = mu;
            self.nonces[v].sum = request[4..].to_vec();
        } else if !equal(&digest, &self.nonces[v].request) {
            return Err(Abort::Index);
        }
        Ok(self.session.links.echo(&digest))
    }

    /// Passes if the party holds the request for v, now or by these tags.
    fn hold(&mut self, group: &Group, v: usize, tags: &[u8]) -> Result<(), Abort> {
        let stage = self.stage(v)?;
        if stage == Stage::Fresh {
            return Err(Abort::Index);
        }
        if stage == Stage::Echoed {
            self.session.links.hold(group, &self.nonces[v].request, tags)?;
            self.nonces[v].stage = Stage::Held;
        }
        Ok(())
    }

    /// Round 2, on the index and the tags. The reply holds the shares of the openings.
    pub fn open(&mut self, group: &Group, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.session.on(group)?;
            let v = index(request)?;
            self.hold(group, v, &request[4..])?;
            let mut reply = Vec::new();
            put_values(&mut reply, &self.nonces[v].openings);
            Ok(reply)
        })
    }

    /// Computes the challenge of a held nonce, charges it, and turns the share of the nonce into that of the response.
    #[inline(never)]
    fn charge(&mut self, group: &Group, v: usize, openings: &[u8]) -> Result<(), Abort> {
        let bits = group.row.w_bits;
        let sum = get_vector(&self.nonces[v].sum, 0, bits);
        let (digests, rounded) = self.layout.open(&self.session.sid, v, openings, &sum, bits);
        if !seeds_fit(openings) || !equal(&label::group(&digests), &self.nonces[v].digests) {
            return Err(Abort::Opening);
        }
        let w = nilas::vector::dec_vector(&rounded, bits);
        let found = Challenge::new(&w, &group.basis.column, group.row.radius, &self.nonces[v].mu);
        if !self.ledger.spend(&found.c, 0, group.row.budget) {
            return Err(Abort::Budget);
        }
        respond(&mut self.nonces[v].share, &found.c, &self.share);
        self.nonces[v].stage = Stage::Charged;
        self.nonces[v].sum = Vec::new();
        Ok(())
    }

    /// The lower indexes whose challenge is not charged.
    fn unknown_below(&self, v: usize) -> u64 {
        let mut count = 0;
        for u in 0..v {
            if self.nonces[u].stage != Stage::Charged {
                count += 1;
            }
        }
        count
    }

    /// Round 3. The request holds the index, a byte that is 1 if a response is wanted, the openings and, for a party
    /// that does not hold the request, the tags. The reply is the share of the response, or empty.
    pub fn answer(&mut self, group: &Group, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.session.on(group)?;
            let v = index(request)?;
            let end = 5 + SEED_LEN * (group.f + 1);
            if request.len() != end && request.len() != end + TAG_LEN * group.n {
                return Err(Abort::Malformed);
            }
            if request[4] > 1 {
                return Err(Abort::Malformed);
            }
            self.hold(group, v, &request[end..])?;
            if self.nonces[v].stage == Stage::Held {
                self.charge(group, v, &request[5..end])?;
            }
            let mut reply = Vec::new();
            if request[4] == 1 {
                if WORST * self.unknown_below(v) > self.ledger.headroom(group.row.budget) as u64 {
                    return Err(Abort::Budget);
                }
                put_values(&mut reply, &self.nonces[v].share);
            }
            Ok(reply)
        })
    }

    /// Wipes the share of the response of a charged nonce, once its attempt is over. The shares of the openings stay,
    /// so that the index can be replayed for parties that missed its challenge. Round 3 then sends no share for it.
    pub fn forget(&mut self, v: usize) {
        if v < self.nonces.len() && self.nonces[v].stage == Stage::Charged {
            self.nonces[v].share.zeroize();
        }
    }
}
