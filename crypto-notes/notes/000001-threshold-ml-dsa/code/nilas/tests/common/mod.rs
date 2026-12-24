//! Honest runs over the metered network, for tests, the demo and the benchmark.
#![allow(dead_code, clippy::type_complexity)]
use harness::meter::{Silence, all};
use harness::seed::Seeds;
use harness::{Meter, Phase, To, stock};
use mldsa::Set;
use nilas::certificate::{Identity, Terms};
use nilas::coordinator::{Fault, Key, Opening};
use nilas::list::{Group, List};
use nilas::party::{Nonce, Offer, Signer};
use nilas::{Abort, Seed};

/// Why a run stopped.
#[derive(Debug, PartialEq)]
pub enum Stop {
    /// The party with this number refused.
    Refused(u8, Abort),
    /// A message to or from this party was dropped.
    Silent(u8),
    /// The coordinator retired the key, and blames nobody.
    Retired,
    /// The coordinator stopped.
    Fault(Fault),
}

impl From<Fault> for Stop {
    fn from(fault: Fault) -> Stop {
        Stop::Fault(fault)
    }
}

/// A list, its parties' lasting secrets and a source of seeds.
pub struct World {
    pub list: Vec<u8>,
    pub group: Group,
    pub identities: Vec<Identity>,
    pub seeds: Seeds,
    /// The terms that all applications approve.
    pub terms: Terms,
    counter: u64,
}

/// A key with the states of its signers.
pub struct Live {
    pub ids: Vec<usize>,
    pub signers: Vec<Signer>,
    pub key: Key,
    pub certificate: Vec<u8>,
    /// Sessions that were revealed and not combined.
    pub open: u32,
    /// Whether the coordinator asks its ledger before each request, as an honest one does.
    pub careful: bool,
}

/// The domain of the deployment.
pub const DOMAIN: [u8; 32] = [9; 32];

pub fn terms() -> Terms {
    Terms { not_before: 100, not_after: 200, note: Vec::new() }
}

pub fn numbers(ids: &[usize]) -> Vec<u8> {
    ids.iter().map(|&i| i as u8 + 1).collect()
}

/// All states and replies of a round, or the first party that gave none.
pub fn split<Q>(
    ids: &[usize],
    moves: Vec<Result<(Q, Vec<u8>), Silence<Abort>>>,
) -> Result<(Vec<Q>, Vec<Vec<u8>>), Stop> {
    match all(moves) {
        Ok(moves) => Ok(moves.into_iter().unzip()),
        Err((j, Silence::Aborted(why))) => Err(Stop::Refused(ids[j] as u8 + 1, why)),
        Err((j, Silence::Dropped)) => Err(Stop::Silent(ids[j] as u8 + 1)),
    }
}

/// Checks a signature with the stock verifiers, and notes it.
fn signed(meter: &mut Meter, live: &Live, ctx: &[u8], message: &[u8], signature: Vec<u8>) -> Vec<u8> {
    stock::assert_verifies(live.key.public_key(), ctx, message, &signature);
    meter.signed();
    signature
}

/// Cuts each reply in two.
fn cut(replies: Vec<Vec<u8>>, at: usize) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    replies.iter().map(|r| r.split_at(at.min(r.len()))).map(|(a, b)| (a.to_vec(), b.to_vec())).unzip()
}

impl World {
    pub fn new(set: Set, t: usize, n: usize, seeds: Seeds) -> World {
        let identities: Vec<_> =
            (0..n).map(|i| Identity::from_seed(set, &seeds.get("identity", i, 0)).unwrap()).collect();
        let keys: Vec<_> = identities.iter().map(|k| k.public_key().to_vec()).collect();
        let list = List::encode(set, t, 1000, &keys);
        World {
            group: Group::new(&list, &DOMAIN).unwrap(),
            list,
            identities,
            seeds,
            terms: terms(),
            counter: 0,
        }
    }

    /// A number that no earlier step used.
    pub fn next(&mut self) -> u64 {
        self.counter += 1;
        self.counter
    }

    /// One round of offers.
    pub fn offers(&mut self, meter: &mut Meter, ids: &[usize]) -> Result<(Vec<Offer>, Vec<Vec<u8>>), Stop> {
        let (k, seeds, group) = (self.next(), self.seeds, &self.group);
        split(
            ids,
            meter.round_by_value(ids, vec![(); ids.len()], To::All(&[]), |i, _, _| {
                Offer::new(group, i as u8 + 1, &seeds.get("share", i, k), &seeds.get("lasting", i, 0))
            }),
        )
    }

    /// Key generation in three rounds.
    pub fn keygen(&mut self, meter: &mut Meter, ids: &[usize]) -> Result<Live, Stop> {
        meter.begin(Phase::Keygen);
        let (offers, sent) = self.offers(meter, ids)?;
        let (k, seeds, group, terms) = (self.next(), self.seeds, &self.group, self.terms.clone());
        let salt = ct::open(seeds.get("salt", 0, k));
        let (opening, request) =
            meter.coordinator(|| Opening::new(group, &numbers(ids), &sent, &salt, &terms))?;
        let moves =
            meter.round_by_value(ids, offers, To::All(&request), |_, offer, m| offer.open(group, m, &terms));
        let (opened, openings) = split(ids, moves)?;
        let (key, request) = meter.coordinator(|| opening.finish(group, &openings))?;
        let moves = meter.round_by_value(ids, opened, To::All(&request), |i, opened, m| {
            let (signer, statement) = opened.finish(group, m)?;
            Ok((signer, statement.vouch(group, &self.identities[i], &seeds.get("vouch", i, k))?))
        });
        let (signers, vouches) = split(ids, moves)?;
        let certificate = meter.coordinator(|| key.certificate(group, &vouches))?;
        Ok(Live { ids: ids.to_vec(), signers, key, certificate, open: 0, careful: true })
    }

    /// One round ahead of the message, in which each signer commits to a nonce.
    pub fn commit(&mut self, meter: &mut Meter, live: &mut Live) -> Result<(Vec<Nonce>, Vec<Vec<u8>>), Stop> {
        meter.begin(Phase::Offline);
        self.draw(meter, live)
    }

    /// The same round in the phase that has begun.
    fn draw(&mut self, meter: &mut Meter, live: &mut Live) -> Result<(Vec<Nonce>, Vec<Vec<u8>>), Stop> {
        let (k, seeds, group) = (self.next(), self.seeds, &self.group);
        let states: Vec<_> = live.signers.iter_mut().collect();
        let moves = meter.round_by_value(&live.ids, states, To::All(&[]), |i, signer, _| {
            signer.commit(group, &seeds.get("nonce", i, k))
        });
        split(&live.ids, moves)
    }

    /// The two rounds after the message. None is a session that failed with nobody to blame.
    pub fn session(
        &mut self,
        meter: &mut Meter,
        live: &mut Live,
        nonces: (Vec<Nonce>, Vec<Vec<u8>>),
        ctx: &[u8],
        message: &[u8],
    ) -> Result<Option<Vec<u8>>, Stop> {
        meter.begin(Phase::Online);
        let (k, group, ids) = (self.next(), &self.group, &live.ids);
        if live.careful && !meter.coordinator(|| live.key.room_beside(group, live.open)) {
            return Err(Stop::Retired);
        }
        let salt = ct::open(self.seeds.get("salt", 0, k));
        let (session, request) =
            meter.coordinator(|| live.key.reveal(group, &nonces.1, &salt, ctx, message))?;
        live.open += 1;
        let states: Vec<_> = live.signers.iter_mut().zip(nonces.0).collect();
        let moves = meter.round_by_value(ids, states, To::All(&request), |_, (signer, nonce), m| {
            signer.reveal(group, nonce, m, ctx, message)
        });
        let (bound, openings) = split(ids, moves)?;
        let (asked, request) = meter.coordinator(|| session.answer(group, &live.key, &openings))?;
        if live.careful && !meter.coordinator(|| live.key.fits(group, &asked, live.open - 1)) {
            return Err(Stop::Retired);
        }
        let states: Vec<_> = live.signers.iter_mut().zip(bound).collect();
        let moves = meter.round_by_value(ids, states, To::All(&request), |_, (signer, bound), m| {
            Ok(((), signer.answer(group, bound, m)?))
        });
        let (_, responses) = split(ids, moves)?;
        let signature = meter.coordinator(|| live.key.combine(group, asked, &responses))?;
        live.open -= 1;
        meter.attempts(1, signature.is_some() as u64);
        Ok(signature)
    }

    /// One Commit ahead of the message, and sessions until one signs. Stock verifiers check the result.
    pub fn sign(
        &mut self,
        meter: &mut Meter,
        live: &mut Live,
        ctx: &[u8],
        message: &[u8],
    ) -> Result<Vec<u8>, Stop> {
        let nonces = self.commit(meter, live)?;
        match self.session(meter, live, nonces, ctx, message)? {
            Some(signature) => Ok(signed(meter, live, ctx, message, signature)),
            None => self.again(meter, live, ctx, message),
        }
    }

    /// Further sessions after one that failed. The message is known, so their Commits count as online.
    pub fn again(
        &mut self,
        meter: &mut Meter,
        live: &mut Live,
        ctx: &[u8],
        message: &[u8],
    ) -> Result<Vec<u8>, Stop> {
        loop {
            meter.restart(Phase::Offline);
            meter.book(Phase::Online);
            let nonces = self.draw(meter, live)?;
            if let Some(signature) = self.session(meter, live, nonces, ctx, message)? {
                return Ok(signed(meter, live, ctx, message, signature));
            }
        }
    }

    /// Bytes that a party keeps for all keys of the list: the list, the domain, the seed of its identity key and its
    /// lasting secret.
    pub fn lasting(&self) -> usize {
        self.list.len() + DOMAIN.len() + 32 + size_of::<Seed>()
    }

    /// A new key and its first session in three rounds after the message, with offers made ahead. A nonce
    /// commitment rides on the reply to Open, and Finish travels with Reveal.
    pub fn first(
        &mut self,
        meter: &mut Meter,
        ids: &[usize],
        message: &[u8],
    ) -> Result<(Live, Option<Vec<u8>>), Stop> {
        meter.begin(Phase::Offline);
        let (offers, sent) = self.offers(meter, ids)?;
        meter.begin(Phase::Online);
        let (k, seeds, group, terms) = (self.next(), self.seeds, &self.group, self.terms.clone());
        let salt = ct::open(seeds.get("salt", 0, k));
        let (opening, request) =
            meter.coordinator(|| Opening::new(group, &numbers(ids), &sent, &salt, &terms))?;
        let moves = meter.round_by_value(ids, offers, To::All(&request), |i, offer, m| {
            let (mut opened, opening) = offer.open(group, m, &terms)?;
            let (nonce, commitment) = opened.commit(group, &seeds.get("nonce", i, k))?;
            Ok(((opened, nonce), [opening, commitment].concat()))
        });
        let (states, replies) = split(ids, moves)?;
        let (openings, commitments) = cut(replies, 48);
        let (mut key, finish) = meter.coordinator(|| opening.finish(group, &openings))?;
        let salt = ct::open(seeds.get("salt", 1, k));
        let (session, reveal) = meter.coordinator(|| key.reveal(group, &commitments, &salt, b"", message))?;
        let (a, request) = meter.coordinator(|| (finish.len(), [finish, reveal].concat()));
        let moves = meter.round_by_value(ids, states, To::All(&request), |i, (opened, nonce), m| {
            let (finish, reveal) = m.split_at(a.min(m.len()));
            let (mut signer, statement) = opened.finish(group, finish)?;
            let vouch = statement.vouch(group, &self.identities[i], &seeds.get("vouch", i, k))?;
            let (bound, opening) = signer.reveal(group, nonce, reveal, b"", message)?;
            Ok(((signer, bound), [opening, vouch].concat()))
        });
        let (states, replies) = split(ids, moves)?;
        let (openings, vouches) = cut(replies, 48);
        let certificate = meter.coordinator(|| key.certificate(group, &vouches))?;
        let (asked, request) = meter.coordinator(|| session.answer(group, &key, &openings))?;
        if !meter.coordinator(|| key.fits(group, &asked, 0)) {
            return Err(Stop::Retired);
        }
        let moves = meter.round_by_value(ids, states, To::All(&request), |_, (mut signer, bound), m| {
            let response = signer.answer(group, bound, m)?;
            Ok((signer, response))
        });
        let (signers, responses) = split(ids, moves)?;
        let signature = meter.coordinator(|| key.combine(group, asked, &responses))?;
        meter.attempts(1, signature.is_some() as u64);
        if let Some(signature) = &signature {
            stock::assert_verifies(key.public_key(), b"", message, signature);
            meter.signed();
        }
        Ok((Live { ids: ids.to_vec(), signers, key, certificate, open: 0, careful: true }, signature))
    }
}
