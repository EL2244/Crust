//! Nilas as the signer of short-lived keys.
//!
//! A request is a tag and the bytes of Nilas's step. A commitment to the next nonce rides on the
//! replies to Open and to Answer.

use crate::alt::card::{Card, VOUCH, statement};
use crate::alt::signer::{Ask, Seed, Short, Step};
use chain_core::{Digest, KEY, committee::Committee};
use mldsa::Set;
use nilas::certificate::Terms;
use nilas::coordinator::{Asked, Fault, Key, Opening, Session};
use nilas::list::{Group, List};
use nilas::party::{Bound, Nonce, Offer, Opened, Signer, message_of};
use zeroize::Zeroizing;

const OPEN: u8 = 0;
const FINISH: u8 = 1;
const REVEAL: u8 = 2;
const ANSWER: u8 = 3;
/// Bytes of an opening.
const OPENING: usize = 48;

/// What a node brings to all terms.
#[derive(Clone)]
pub struct Setup {
    /// A value that nobody chose, drawn once for the chain. It fixes the matrix of all keys.
    pub deployment: [u8; 32],
    /// A secret that the node draws once. It protects shares if later seeds can be predicted.
    pub lasting: Zeroizing<Seed>,
}

impl Setup {
    pub fn new(deployment: [u8; 32], secret: &Seed) -> Self {
        Self { deployment, lasting: Zeroizing::new(*secret) }
    }
}

/// Nilas on the vote keys of one term.
pub struct Nilas {
    group: Box<Group>,
    lasting: Zeroizing<Seed>,
}

/// A member's state.
pub enum Run {
    Offered(Box<Offer>),
    Opened(Box<Opened>, Box<Nonce>),
    Live { signer: Box<Signer>, key: Vec<u8>, nonce: Option<Box<Nonce>>, bound: Option<Box<Bound>> },
    Ended,
}

enum Phase {
    Opening(Box<Opening>),
    Finishing,
    Idle,
    Revealing(Box<Session>),
    Answering(Box<Asked>),
}

/// The coordinator's state.
pub struct Lead {
    signers: Vec<usize>,
    key: Option<Box<Key>>,
    commitments: Option<Vec<Vec<u8>>>,
    /// The nonces that each signer has made.
    made: u32,
    phase: Phase,
}

/// The chain's terms go into Nilas's free bytes. Its dates stay open, since the chain's terms fix
/// the heights.
fn terms(note: &[u8]) -> Terms {
    Terms { not_before: 0, not_after: u64::MAX, note: note.to_vec() }
}

fn tagged(tag: u8, request: &[u8]) -> Vec<u8> {
    [&[tag], request].concat()
}

fn salt(seed: &Seed) -> [u8; 32] {
    std::array::from_fn(|i| seed[i])
}

fn blamed(fault: Fault) -> Vec<usize> {
    fault.party.map(|party| usize::from(party) - 1).into_iter().collect()
}

/// Splits each reply at `at`. A shorter reply keeps all in its first part.
fn split(replies: &[Vec<u8>], at: usize) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    replies
        .iter()
        .map(|reply| reply.split_at(at.min(reply.len())))
        .map(|(a, b)| (a.to_vec(), b.to_vec()))
        .unzip()
}

impl Nilas {
    fn commitment(&self) -> usize {
        64 + 192 * self.group.row().w_bits as usize
    }

    /// Keeps the commitments for the next attempt. A signer sends none once it has made all that a key
    /// allows, and any other length is a fault.
    fn keep(&self, lead: &mut Lead, commitments: Vec<Vec<u8>>) -> Result<(), Vec<usize>> {
        let due = if lead.made < self.group.row().cap { self.commitment() } else { 0 };
        let wrong = lead.signers.iter().zip(&commitments).filter(|(_, c)| c.len() != due);
        let wrong: Vec<usize> = wrong.map(|(i, _)| *i).collect();
        lead.made += 1;
        lead.commitments = (due > 0).then_some(commitments);
        if wrong.is_empty() { Ok(()) } else { Err(wrong) }
    }

    fn advance(&self, lead: &mut Lead, replies: &[Vec<u8>]) -> Result<Step, Vec<usize>> {
        let group = &self.group;
        match (std::mem::replace(&mut lead.phase, Phase::Idle), &mut lead.key) {
            (Phase::Opening(opening), _) => {
                let (openings, commitments) = split(replies, OPENING);
                let (key, request) = opening.finish(group, &openings).map_err(blamed)?;
                self.keep(lead, commitments)?;
                lead.key = Some(Box::new(key));
                lead.phase = Phase::Finishing;
                Ok(Step::Send(tagged(FINISH, &request)))
            }
            (Phase::Finishing, _) => Ok(Step::Ready),
            (Phase::Revealing(session), Some(key)) => {
                let (asked, request) = session.answer(group, key, replies).map_err(blamed)?;
                lead.phase = Phase::Answering(Box::new(asked));
                Ok(Step::Send(tagged(ANSWER, &request)))
            }
            (Phase::Answering(asked), Some(key)) => {
                let (responses, commitments) = split(replies, 160 * group.row().z_bits as usize);
                let signature = key.combine(group, *asked, &responses).map_err(blamed)?;
                self.keep(lead, commitments)?;
                Ok(signature.map_or(Step::Missed, Step::Signed))
            }
            _ => Err(Vec::new()),
        }
    }
}

/// Nilas's list of the vote keys of `committee`.
fn list(committee: &Committee, signers: usize) -> Vec<u8> {
    let keys: Vec<Vec<u8>> = committee.members().iter().map(|member| member.key.to_vec()).collect();
    List::encode(Set::MlDsa65, signers, u64::MAX, &keys)
}

fn vouch(list: &List, card: &Card) -> Vec<u8> {
    let parties: Vec<u8> = card.signers.iter().map(|i| *i as u8 + 1).collect();
    let said = nilas::certificate::statement(list, &parties, &card.key, &terms(&card.terms.encode()));
    statement(VOUCH, &crate::alt::ext::hash(b"side-signer/vouch", &said))
}

/// The body of a vouch for `card` in `committee`: the digest of the string for which Nilas's signers
/// vouch, on the list with threshold `signers`.
pub fn vouch_in(committee: &Committee, signers: usize, card: &Card) -> Option<Vec<u8>> {
    let fits = committee.size() <= 128 && signers <= committee.size() && card.members == committee.size();
    Some(vouch(&List::decode(&list(committee, fits.then_some(signers)?)).ok()?, card))
}

impl Short for Nilas {
    type Setup = Setup;
    type Run = Run;
    type Lead = Lead;

    fn new(setup: &Self::Setup, committee: &Committee, _: &Digest, signers: usize) -> Option<Self> {
        if committee.size() > 128 || signers > committee.size() {
            return None;
        }
        // A corrupt member may list another's vote key. Vouches name the place, so such a list serves.
        let group = Group::of(&list(committee, signers), &setup.deployment).ok()?;
        Some(Self { group: Box::new(group), lasting: setup.lasting.clone() })
    }

    fn vouch(&self, card: &Card) -> Vec<u8> {
        vouch(self.group.list(), card)
    }

    fn offer(&self, me: usize, seed: &Seed) -> (Run, Vec<u8>) {
        match Offer::new(&self.group, me as u8 + 1, seed, &self.lasting) {
            Ok((offer, reply)) => (Run::Offered(Box::new(offer)), reply),
            Err(_) => (Run::Ended, Vec::new()),
        }
    }

    fn ask<'a>(&self, request: &'a [u8]) -> Option<Ask<'a>> {
        let (tag, rest) = request.split_first()?;
        match *tag {
            OPEN => {
                let (asked, end) = Terms::decode(rest, 0).ok()?;
                let parties =
                    rest.get(end..end + self.group.list().t).filter(|p| self.group.list().rising(p))?;
                let signers = parties.iter().map(|party| usize::from(*party) - 1).collect();
                Some(Ask::Open { signers, terms: &rest[end - asked.note.len()..end] })
            }
            FINISH => Some(Ask::Finish),
            REVEAL => {
                let (_, message) = message_of(&self.group, rest).ok()?;
                Some(Ask::Reveal { message: &rest[rest.len() - message.len()..] })
            }
            ANSWER => Some(Ask::Answer),
            _ => None,
        }
    }

    fn serve(&self, run: &mut Run, request: &[u8], seed: &Seed) -> Option<Vec<u8>> {
        let group = &self.group;
        let ask = self.ask(request)?;
        if let Run::Live { signer, nonce, bound, .. } = run {
            return match ask {
                Ask::Reveal { message } => {
                    let (made, opening) =
                        signer.reveal(group, *nonce.take()?, &request[1..], &[], message).ok()?;
                    *bound = Some(Box::new(made));
                    Some(opening)
                }
                Ask::Answer => {
                    let mut reply = signer.answer(group, *bound.take()?, &request[1..]).ok()?;
                    if let Ok((next, commitment)) = signer.commit(group, seed) {
                        *nonce = Some(Box::new(next));
                        reply.extend_from_slice(&commitment);
                    }
                    Some(reply)
                }
                _ => None,
            };
        }
        match (std::mem::replace(run, Run::Ended), ask) {
            (Run::Offered(offer), Ask::Open { terms: note, .. }) => {
                let (mut opened, opening) = offer.open(group, &request[1..], &terms(note)).ok()?;
                let (nonce, commitment) = opened.commit(group, seed).ok()?;
                *run = Run::Opened(Box::new(opened), Box::new(nonce));
                Some([opening, commitment].concat())
            }
            (Run::Opened(opened, nonce), Ask::Finish) => {
                let (signer, statement) = opened.finish(group, &request[1..]).ok()?;
                let at = 65 + group.list().t;
                let key = statement.bytes()[at..at + KEY].to_vec();
                *run = Run::Live { signer: Box::new(signer), key, nonce: Some(nonce), bound: None };
                Some(Vec::new())
            }
            _ => None,
        }
    }

    fn key(&self, run: &Run) -> Option<Vec<u8>> {
        match run {
            Run::Live { key, .. } => Some(key.clone()),
            _ => None,
        }
    }

    fn accepts(&self, run: &Run, place: usize, opening: &[u8]) -> bool {
        matches!(run, Run::Live { signer, bound: Some(bound), .. } if bound.accepts(&self.group, signer, place, opening))
    }

    fn answer(&self, openings: &[Vec<u8>]) -> Vec<u8> {
        tagged(ANSWER, &openings.concat())
    }

    fn lead(
        &self,
        signers: &[usize],
        note: &[u8],
        offers: &[Vec<u8>],
        seed: &Seed,
    ) -> Result<(Lead, Vec<u8>), Vec<usize>> {
        let parties: Vec<u8> = signers.iter().map(|i| *i as u8 + 1).collect();
        let (opening, request) =
            Opening::new(&self.group, &parties, offers, &salt(seed), &terms(note)).map_err(blamed)?;
        let lead = Lead {
            signers: signers.to_vec(),
            key: None,
            commitments: None,
            made: 0,
            phase: Phase::Opening(Box::new(opening)),
        };
        Ok((lead, tagged(OPEN, &request)))
    }

    fn step(&self, lead: &mut Lead, replies: &[Vec<u8>]) -> Step {
        self.advance(lead, replies).unwrap_or_else(Step::Blamed)
    }

    fn public(&self, lead: &Lead) -> Option<Vec<u8>> {
        Some(lead.key.as_ref()?.public_key().to_vec())
    }

    fn sign(&self, lead: &mut Lead, message: &[u8], seed: &Seed) -> Option<Vec<u8>> {
        let key = lead.key.as_ref().filter(|key| !key.spent(&self.group))?;
        let (session, request) =
            key.reveal(&self.group, &lead.commitments.take()?, &salt(seed), &[], message).ok()?;
        lead.phase = Phase::Revealing(Box::new(session));
        Some(tagged(REVEAL, &request))
    }
}
