//! Nilas as the signer of short-lived keys.
//!
//! A request is a tag and the bytes of Nilas's step. A commitment to the next nonce rides on the
//! replies to Open and to Answer.

use crate::card::{Card, VOUCH, statement};
use crate::signer::{Ask, Lasting, Seed, Short, Step, lasting};
use chain_core::{Digest, KEY, committee::Committee};
use mldsa::Set;
use nilas::certificate::Terms;
use nilas::coordinator::{Asked, Fault, Key, Opening, Session};
use nilas::list::{Group, List};
use nilas::party::{Bound, Nonce, Offer, Opened, Signer, message_of};

const OPEN: u8 = 0;
const FINISH: u8 = 1;
const REVEAL: u8 = 2;
const ANSWER: u8 = 3;
/// Bytes of an opening.
const OPENING: usize = 48;

/// What a node brings to all terms.
pub struct Setup {
    /// A value that nobody chose, drawn once for the chain. It fixes the matrix of all keys.
    pub deployment: [u8; 32],
    /// A secret that the node draws once. It protects shares if later seeds can be predicted.
    pub lasting: Lasting,
}

impl Setup {
    /// The set-up with a copy of the secret, which is filled on the heap. The caller wipes its own copy.
    pub fn new(deployment: [u8; 32], secret: &Seed) -> Self {
        Self { deployment, lasting: lasting(secret) }
    }
}

/// Nilas on the vote keys of one term.
pub struct Nilas {
    group: Box<Group>,
    lasting: Lasting,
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
    let mut out = vec![tag];
    out.extend_from_slice(request);
    out
}

fn salt(seed: &Seed) -> [u8; 32] {
    let mut out = [0; 32];
    out.copy_from_slice(&seed[..32]);
    out
}

fn blamed(fault: Fault) -> Vec<usize> {
    match fault.party {
        Some(party) => vec![usize::from(party) - 1],
        None => Vec::new(),
    }
}

/// Nilas's numbers of these members.
fn parties(members: &[usize]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..members.len() {
        out.push(members[i] as u8 + 1);
    }
    out
}

/// The members with these numbers of Nilas.
fn members(parties: &[u8]) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..parties.len() {
        out.push(usize::from(parties[i]) - 1);
    }
    out
}

/// Splits each reply at `at`. A shorter reply keeps all in its first part.
fn split(replies: &[Vec<u8>], at: usize) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let (mut heads, mut tails) = (Vec::new(), Vec::new());
    for i in 0..replies.len() {
        let end = at.min(replies[i].len());
        heads.push(replies[i][..end].to_vec());
        tails.push(replies[i][end..].to_vec());
    }
    (heads, tails)
}

/// The signers whose commitments do not have `due` bytes.
fn wrong(signers: &[usize], commitments: &[Vec<u8>], due: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..signers.len().min(commitments.len()) {
        if commitments[i].len() != due {
            out.push(signers[i]);
        }
    }
    out
}

impl Nilas {
    fn commitment(&self) -> usize {
        64 + 192 * self.group.row().w_bits as usize
    }

    /// Keeps the commitments for the next attempt. A signer sends none once it has made all that a key
    /// allows, and any other length is a fault.
    fn keep(&self, lead: &mut Lead, commitments: Vec<Vec<u8>>) -> Result<(), Vec<usize>> {
        let due = if lead.made < self.group.row().cap { self.commitment() } else { 0 };
        let wrong = wrong(&lead.signers, &commitments, due);
        lead.made += 1;
        lead.commitments = (due > 0).then_some(commitments);
        if wrong.is_empty() { Ok(()) } else { Err(wrong) }
    }

    fn advance(&self, lead: &mut Lead, replies: &[Vec<u8>]) -> Result<Step, Vec<usize>> {
        match std::mem::replace(&mut lead.phase, Phase::Idle) {
            Phase::Opening(opening) => self.opened(lead, *opening, replies),
            Phase::Finishing => Ok(Step::Ready),
            Phase::Revealing(session) => self.revealed(lead, *session, replies),
            Phase::Answering(asked) => self.answered(lead, *asked, replies),
            Phase::Idle => Err(Vec::new()),
        }
    }

    fn opened(&self, lead: &mut Lead, opening: Opening, replies: &[Vec<u8>]) -> Result<Step, Vec<usize>> {
        let (openings, commitments) = split(replies, OPENING);
        let (key, request) = match opening.finish(&self.group, &openings) {
            Ok(made) => made,
            Err(fault) => return Err(blamed(fault)),
        };
        self.keep(lead, commitments)?;
        lead.key = Some(Box::new(key));
        lead.phase = Phase::Finishing;
        Ok(Step::Send(tagged(FINISH, &request)))
    }

    fn revealed(&self, lead: &mut Lead, session: Session, replies: &[Vec<u8>]) -> Result<Step, Vec<usize>> {
        let Some(key) = &mut lead.key else {
            return Err(Vec::new());
        };
        match session.answer(&self.group, key, replies) {
            Ok((asked, request)) => {
                lead.phase = Phase::Answering(Box::new(asked));
                Ok(Step::Send(tagged(ANSWER, &request)))
            }
            Err(fault) => Err(blamed(fault)),
        }
    }

    fn answered(&self, lead: &mut Lead, asked: Asked, replies: &[Vec<u8>]) -> Result<Step, Vec<usize>> {
        let (responses, commitments) = split(replies, 160 * self.group.row().z_bits as usize);
        let Some(key) = &mut lead.key else {
            return Err(Vec::new());
        };
        let signature = match key.combine(&self.group, asked, &responses) {
            Ok(signature) => signature,
            Err(fault) => return Err(blamed(fault)),
        };
        self.keep(lead, commitments)?;
        match signature {
            Some(signature) => Ok(Step::Signed(signature)),
            None => Ok(Step::Missed),
        }
    }

    /// What an Open is for.
    fn open(&self, request: &[u8]) -> Option<Ask> {
        let (asked, end) = Terms::decode(request, 0).ok()?;
        let after = end + self.group.list().t;
        if after > request.len() || !self.group.list().rising(&request[end..after]) {
            return None;
        }
        let terms = request[end - asked.note.len()..end].to_vec();
        Some(Ask::Open { signers: members(&request[end..after]), terms })
    }

    fn reveal(&self, run: &mut Run, request: &[u8], message: &[u8]) -> Option<Vec<u8>> {
        let Run::Live { signer, nonce, bound, .. } = run else {
            return None;
        };
        let (made, opening) = signer.reveal(&self.group, *nonce.take()?, request, &[], message).ok()?;
        *bound = Some(Box::new(made));
        Some(opening)
    }

    fn respond(&self, run: &mut Run, request: &[u8], seed: &Seed) -> Option<Vec<u8>> {
        let Run::Live { signer, nonce, bound, .. } = run else {
            return None;
        };
        let mut reply = signer.answer(&self.group, *bound.take()?, request).ok()?;
        if let Ok((next, commitment)) = signer.commit(&self.group, seed) {
            *nonce = Some(Box::new(next));
            reply.extend_from_slice(&commitment);
        }
        Some(reply)
    }

    /// A step of a run that has no key yet. A step that fails ends the run.
    fn form(&self, run: &mut Run, ask: Ask, request: &[u8], seed: &Seed) -> Option<Vec<u8>> {
        let group = &self.group;
        match (std::mem::replace(run, Run::Ended), ask) {
            (Run::Offered(offer), Ask::Open { terms: note, .. }) => {
                let (mut opened, mut reply) = offer.open(group, request, &terms(&note)).ok()?;
                let (nonce, commitment) = opened.commit(group, seed).ok()?;
                *run = Run::Opened(Box::new(opened), Box::new(nonce));
                reply.extend_from_slice(&commitment);
                Some(reply)
            }
            (Run::Opened(opened, nonce), Ask::Finish) => {
                let (signer, statement) = opened.finish(group, request).ok()?;
                let at = 65 + group.list().t;
                let key = statement.bytes()[at..at + KEY].to_vec();
                *run = Run::Live { signer: Box::new(signer), key, nonce: Some(nonce), bound: None };
                Some(Vec::new())
            }
            _ => None,
        }
    }
}

/// Nilas's list of the vote keys of `committee`.
fn key_list(committee: &Committee, signers: usize) -> Vec<u8> {
    let (members, mut keys) = (committee.members(), Vec::new());
    for i in 0..members.len() {
        keys.push(members[i].key.to_vec());
    }
    List::encode(Set::MlDsa65, signers, u64::MAX, &keys)
}

fn vouch(list: &List, card: &Card) -> Vec<u8> {
    let parties = parties(&card.signers);
    let said = nilas::certificate::statement(list, &parties, &card.key, &terms(&card.terms.encode()));
    statement(VOUCH, &crate::ext::hash(b"side-signer/vouch", &said))
}

/// The body of a vouch for `card` in `committee`: the digest of the string for which Nilas's signers
/// vouch, on the list with threshold `signers`.
pub fn vouch_in(committee: &Committee, signers: usize, card: &Card) -> Option<Vec<u8>> {
    let fits = committee.size() <= 128 && signers <= committee.size() && card.members == committee.size();
    Some(vouch(&List::decode(&key_list(committee, fits.then_some(signers)?)).ok()?, card))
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
        let group = Group::of(&key_list(committee, signers), &setup.deployment).ok()?;
        Some(Self { group: Box::new(group), lasting: lasting(&setup.lasting) })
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

    fn ask(&self, request: &[u8]) -> Option<Ask> {
        let (tag, rest) = request.split_first()?;
        match *tag {
            OPEN => self.open(rest),
            FINISH => Some(Ask::Finish),
            REVEAL => {
                let (_, message) = message_of(&self.group, rest).ok()?;
                Some(Ask::Reveal { message: rest[rest.len() - message.len()..].to_vec() })
            }
            ANSWER => Some(Ask::Answer),
            _ => None,
        }
    }

    fn serve(&self, run: &mut Run, request: &[u8], seed: &Seed) -> Option<Vec<u8>> {
        let ask = self.ask(request)?;
        if !matches!(run, Run::Live { .. }) {
            return self.form(run, ask, &request[1..], seed);
        }
        match ask {
            Ask::Reveal { message } => self.reveal(run, &request[1..], &message),
            Ask::Answer => self.respond(run, &request[1..], seed),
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
        match run {
            Run::Live { signer, bound: Some(bound), .. } => {
                bound.accepts(&self.group, signer, place, opening)
            }
            _ => false,
        }
    }

    fn answer(&self, openings: &[Vec<u8>]) -> Vec<u8> {
        let mut out = vec![ANSWER];
        for i in 0..openings.len() {
            out.extend_from_slice(&openings[i]);
        }
        out
    }

    fn lead(
        &self,
        signers: &[usize],
        note: &[u8],
        offers: &[Vec<u8>],
        seed: &Seed,
    ) -> Result<(Lead, Vec<u8>), Vec<usize>> {
        let opened = Opening::new(&self.group, &parties(signers), offers, &salt(seed), &terms(note));
        let (opening, request) = match opened {
            Ok(made) => made,
            Err(fault) => return Err(blamed(fault)),
        };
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
        match self.advance(lead, replies) {
            Ok(step) => step,
            Err(members) => Step::Blamed(members),
        }
    }

    fn public(&self, lead: &Lead) -> Option<Vec<u8>> {
        Some(lead.key.as_ref()?.public_key().to_vec())
    }

    fn sign(&self, lead: &mut Lead, message: &[u8], seed: &Seed) -> Option<Vec<u8>> {
        let key = lead.key.as_ref()?;
        if key.spent(&self.group) {
            return None;
        }
        let (session, request) =
            key.reveal(&self.group, &lead.commitments.take()?, &salt(seed), &[], message).ok()?;
        lead.phase = Phase::Revealing(Box::new(session));
        Some(tagged(REVEAL, &request))
    }
}
