//! The votes of a term, a corrupt coordinator, the judge and the recovery of a root key.
#![allow(dead_code)]

mod sign;

use crate::common::{Member, World, child};
use chain_core::client::Client;
use chain_core::committee::{Committee, quorum};
use chain_core::header::{Header, domain_after, epoch, follows};
use chain_core::vote::{Proposal, Subject, attestation, body};
use chain_core::{Digest, evidence::conflict, list};
use chain_scheme::{Backend, Plain};
use chain_side::card::{self, Card, Terms, on_header};
use chain_side::nilas::{Lead, Nilas, Run, Setup, vouch_in};
use chain_side::signer::{Job, Progress, Root, Short, Step, Voter};
use chain_side::wire::{Form, Message};
use harness::{seed, stock};
use mldsa::Poly;
use moulin_core::field::Fq;
use moulin_majority::committee::Share;
use std::collections::{BTreeMap, BTreeSet};

/// Heights in an epoch.
pub const LENGTH: u64 = 2;

pub type Signatures = BTreeMap<usize, Vec<u8>>;
type Grounds<'a> = &'a [(&'a Subject, &'a [u8])];

/// A list of the lowest count signatures, or of all if there are fewer.
pub fn listed(n: usize, count: usize, signatures: &Signatures) -> Vec<u8> {
    let who: Vec<usize> = signatures.keys().copied().take(count).collect();
    who.iter()
        .fold(list::encode_head(n, &who).unwrap_or_default(), |all, i| [&all[..], &signatures[i]].concat())
}

/// The vote keys of one term. Honest members sign under the voter's rules, and take a header as final on a list
/// that passes. The thief is the network, and signs anything under the keys that it has read.
pub struct Term {
    pub parties: Vec<Member>,
    pub read: BTreeSet<usize>,
    client: Client,
    cast: Vec<Vec<Subject>>,
    /// The newest final header of each member.
    pub tips: Vec<Header>,
}

impl Term {
    /// The running term, in which all members hold the newest header of the scripted chain as final.
    pub fn of<R: Root>(world: &World<R>, read: &[usize]) -> Term {
        let committee = world.parties[0].voters().committee().encode();
        Term {
            parties: world.parties.clone(),
            read: read.iter().copied().collect(),
            client: Client::start(LENGTH, &world.chain[world.opened as usize], &committee).unwrap(),
            cast: vec![Vec::new(); world.n],
            tips: vec![world.chain.last().unwrap().clone(); world.n],
        }
    }

    pub fn committee(&self) -> &Committee {
        self.client.committee()
    }

    pub fn domain(&self) -> Digest {
        *self.client.domain()
    }

    pub fn size(&self) -> usize {
        self.committee().size()
    }

    /// The thief's signatures, under each key that it has read.
    pub fn stolen(&self, body: &[u8]) -> Signatures {
        self.read.iter().filter_map(|&i| Some((i, Voter::sign(&self.parties[i], body)?))).collect()
    }

    fn shown(&self, grounds: Grounds, wanted: &Subject) -> bool {
        let passes =
            |list| list::check(self.committee(), &self.domain(), &body(wanted), quorum(self.size()), list);
        grounds.iter().any(|(subject, list)| body(subject) == body(wanted) && passes(list))
    }

    /// Whether an honest member may cast this vote on block, whose parent is below.
    fn allowed(&self, i: usize, subject: &Subject, block: &Header, below: &Header, grounds: Grounds) -> bool {
        let free = !self.cast[i].iter().any(|earlier| conflict(earlier, subject));
        free && match subject {
            Subject::Nullify { .. } => true,
            Subject::Finalize(p) => self.shown(grounds, &Subject::Notarize(p.clone())),
            Subject::Notarize(p) => {
                let skipped = |view| self.shown(grounds, &Subject::Nullify { epoch: p.epoch, view });
                let notarized = |(subject, _): &(&Subject, &[u8])| match subject {
                    Subject::Notarize(r) => {
                        r.view == p.parent && r.payload == below.digest() && self.shown(grounds, subject)
                    }
                    _ => false,
                };
                let parent = if p.parent == 0 {
                    self.tips[i].digest() == below.digest()
                } else {
                    grounds.iter().any(notarized)
                };
                parent
                    && (p.parent + 1..p.view).all(skipped)
                    && follows(LENGTH, below, block)
                    && block.domain == domain_after(below)
            }
        }
    }

    /// The votes of these honest members, as far as their rules let them vote.
    fn votes(
        &mut self,
        who: &[usize],
        s: &Subject,
        block: &Header,
        below: &Header,
        grounds: Grounds,
    ) -> Signatures {
        let mut out = Signatures::new();
        for &i in who {
            if self.allowed(i, s, block, below, grounds)
                && let Some(signature) = Voter::sign(&self.parties[i], &body(s))
            {
                self.cast[i].push(s.clone());
                out.insert(i, signature);
            }
        }
        out
    }

    /// A list of these votes and the thief's.
    fn joined(&self, subject: &Subject, mut votes: Signatures) -> Vec<u8> {
        votes.extend(self.stolen(&body(subject)));
        listed(self.size(), quorum(self.size()), &votes)
    }

    /// Finalize votes on this header under the thief's keys alone.
    pub fn forged(&self, header: &Header, view: u64, parent: u64) -> Final {
        let list = self.joined(&Subject::Finalize(proposal(header, view, parent)), Signatures::new());
        Final { header: header.clone(), view, parent, list }
    }

    /// Member i is shown a finalization. It takes the header if the list passes and the header stands on its tip.
    /// At a turn its signer's term ends, and the part of the root is handed back.
    pub fn show<R: Root>(&mut self, world: &mut World<R>, i: usize, shown: &Final) -> Option<R> {
        let header = &shown.header;
        if !self.client.finalized(header, shown.view, shown.parent, &shown.list)
            || header.parent != self.tips[i].digest()
        {
            return None;
        }
        self.tips[i] = header.clone();
        if header.is_turn() {
            return world.nodes[i].take()?.close();
        }
        let node = world.nodes[i].as_mut()?;
        node.finalized(header.height, header.digest(), &header.domain, world.now, &mut world.rng);
        None
    }

    /// Whether T attestations of this turn pass, from the members that hold it as final and from the thief.
    pub fn attested(&self, turn: &Header, next: &Committee) -> bool {
        let said = attestation(turn.height, &turn.digest());
        let holds = |i: &usize| self.tips[*i].digest() == turn.digest();
        let mut all: Signatures = (0..self.size())
            .filter(holds)
            .filter_map(|i| Some((i, Voter::sign(&self.parties[i], &said)?)))
            .collect();
        all.extend(self.stolen(&said));
        self.client.clone().turn(turn, &listed(self.size(), quorum(self.size()), &all), &next.encode())
    }
}

/// A header with a list that may be its finalization.
pub struct Final {
    pub header: Header,
    view: u64,
    parent: u64,
    list: Vec<u8>,
}

fn proposal(header: &Header, view: u64, parent: u64) -> Proposal {
    Proposal { epoch: epoch(LENGTH, header.height), view, parent, payload: header.digest().to_vec() }
}

/// The last epoch of a term of seven, with members 3 and 4 corrupt. Member 0 leads views 1 and 2, and member 1 view 3.
/// In view 1 a block is notarized, members 1 and 2 alone see this and vote to finalize it, and the others nullify the
/// view. So this block is skipped, and member 0 proposes another payload. In views 2 and 3 the true block and a turn on it become final, and the members
/// that pass are shown both finalizations. Then the thief reads the keys late, and those that pass erase their keys
/// on T attestations. The count leaves out keys that were read. Last, the thief adds its votes to those on the
/// skipped block.
pub struct Ending {
    pub skipped: Final,
    pub erased: usize,
}

pub fn ending<R: Root>(
    world: &mut World<R>,
    term: &mut Term,
    pass: &[usize],
    late: &[usize],
    turns: bool,
) -> Ending {
    let (honest, early, others) = ([0, 1, 2, 5, 6], [1, 2], [0, 5, 6]);
    let origin = world.chain.last().unwrap().clone();
    let leader = |view: u64| (epoch(LENGTH, origin.height + 1) + view.max(2)) % 7;
    assert_eq!([1, 2, 3].map(leader), [0, 0, 1]);
    let next = <World>::plain(4, Default::default(), 99).parties[0].voters().committee().clone();
    let (skipped, block) = (child(&origin, b"skipped"), child(&origin, b"true"));
    let turn = Header { next: next.digest(), ..child(&block, b"") };

    let first = Subject::Notarize(proposal(&skipped, 1, 0));
    let votes = term.votes(&honest, &first, &skipped, &origin, &[]);
    let notarized = term.joined(&first, votes);
    let old = Subject::Finalize(proposal(&skipped, 1, 0));
    let old_votes = term.votes(&early, &old, &skipped, &origin, &[(&first, &notarized)]);
    let void = Subject::Nullify { epoch: epoch(LENGTH, skipped.height), view: 1 };
    let votes = term.votes(&others, &void, &skipped, &origin, &[]);
    let mut grounds = (void.clone(), term.joined(&void, votes));

    let steps = [(&block, &origin, 2, 0), (&turn, &block, 3, 2)];
    for (header, below, view, parent) in steps.into_iter().take(1 + usize::from(turns)) {
        let notarize = Subject::Notarize(proposal(header, view, parent));
        let votes = term.votes(&honest, &notarize, header, below, &[(&grounds.0, &grounds.1)]);
        grounds = (notarize.clone(), listed(term.size(), quorum(term.size()), &votes));
        let finalize = Subject::Finalize(proposal(header, view, parent));
        let votes = term.votes(&honest, &finalize, header, below, &[(&grounds.0, &grounds.1)]);
        let list = listed(term.size(), quorum(term.size()), &votes);
        let shown = Final { header: header.clone(), view, parent, list };
        pass.iter().for_each(|&i| drop(term.show(world, i, &shown)));
        assert!(pass.iter().all(|&i| term.tips[i].digest() == header.digest()), "honest votes make it final");
        world.chain.push(header.clone());
        world.final_at.push(world.now);
    }
    term.read.extend(late);
    let passed = turns && term.attested(&turn, &next);
    let erase = |i: &&usize| passed && !term.read.contains(i);
    let erased = pass.iter().filter(erase).map(|&i| world.secrets[i].erase()).count();
    let list = term.joined(&old, old_votes);
    Ending { skipped: Final { header: skipped, view: 1, parent: 0, list }, erased }
}

/// A card with the certificates that the thief holds for it.
#[derive(Clone, Default)]
pub struct Papers {
    pub card: Vec<u8>,
    pub certificates: BTreeMap<Form, Vec<u8>>,
}

impl Papers {
    /// Adds the certificates that honest nodes have put out.
    pub fn collect<R: Root>(&mut self, world: &World<R>) {
        for form in [Form::Endorsed, Form::Rooted] {
            if let Some((_, _, certificate)) = world.cards.get(&(card::digest(&self.card), form)) {
                self.certificates.insert(form, certificate.clone());
            }
        }
    }

    /// Shows the card with its vouches to all members.
    pub fn spread<R: Root>(&self, world: &mut World<R>, from: usize) {
        let certificate = self.certificates.get(&Form::Vouched).cloned().unwrap_or_default();
        let message = Message::Card { form: Form::Vouched, card: self.card.clone(), certificate };
        (0..world.n).filter(|to| *to != from).for_each(|to| world.inject(from, to, &message));
    }
}

/// The terms of coordinator me for this height.
pub fn terms<R: Root>(world: &World<R>, term: &Term, me: usize, height: u64) -> Terms {
    let generation = card::generation(term.size(), world.config.slots, height);
    Terms { domain: term.domain(), coordinator: me, generation }
}

/// A stock key of the thief's own.
pub fn own_key() -> (<Plain as Backend>::Secret, Vec<u8>) {
    let (secret, key) = Plain::generate(&seed::fixed("thief", 0));
    (secret, key.to_vec())
}

/// A card on the thief's own key, with the vouches that its vote keys give.
pub fn own_card<R: Root>(world: &World<R>, term: &Term, terms: Terms, signers: &[usize]) -> Papers {
    let n = term.size();
    let made = Card { terms, members: n, signers: signers.to_vec(), key: own_key().1 };
    let mut vouches = term.stolen(&vouch_in(term.committee(), world.config.signers.of(n), &made).unwrap());
    vouches.retain(|i, _| signers.contains(i));
    let certificates = [(Form::Vouched, listed(n, n, &vouches))].into();
    Papers { card: made.encode().unwrap(), certificates }
}

/// A header of the thief's choice at a height that the chain has passed.
pub fn invented<R: Root>(world: &World<R>, height: u64) -> Header {
    Header { parent: [7; 48], ..child(&world.chain[height as usize - 1], b"invented") }
}

/// The signature of the thief's own key on a header.
pub fn own_signature(header: &Header) -> Vec<u8> {
    Plain::sign(&own_key().0, &on_header(&header.digest())).to_vec()
}

/// The clients that take this header although the chain holds another one at its height.
pub fn misled<R: Root>(
    world: &World<R>,
    term: &Term,
    papers: &Papers,
    header: &Header,
    signature: &[u8],
) -> String {
    let (committee, domain, card) = (term.committee(), term.domain(), &papers.card);
    let passes = |(form, certificate): &(&Form, &Vec<u8>)| match form {
        Form::Vouched => {
            card::vouched(committee, &domain, world.config.signers.of(term.size()), card, certificate)
        }
        Form::Endorsed => card::endorsed(committee, &domain, card, certificate),
        Form::Rooted => world.root_key.as_ref().is_some_and(|root| card::rooted(root, card, certificate)),
    };
    let rival = world.chain[header.height as usize].digest() != header.digest();
    let signed = card::signed(world.config.slots, card, header, signature)
        && stock::verifies(&Card::decode(card).unwrap().key, b"", &on_header(&header.digest()), signature);
    let names: Vec<String> = papers
        .certificates
        .iter()
        .filter(passes)
        .map(|(form, _)| format!("{form:?}").to_lowercase())
        .collect();
    if rival && signed && !names.is_empty() { names.join(", ") } else { "nobody".into() }
}

/// A corrupt coordinator. It plays some places of a key itself, and asks the nodes at the other places.
pub struct Desk {
    me: usize,
    signers: Vec<usize>,
    own: BTreeMap<usize, Run>,
    short: Nilas,
    lead: Lead,
    round: u64,
}

type Replies = BTreeMap<usize, (Option<Vec<u8>>, Vec<u8>)>;
const SERIAL: u64 = 9;

fn ask<R: Root>(world: &mut World<R>, me: usize, to: &[usize], message: &Message, wanted: u64) -> Replies {
    world.inbox.clear();
    to.iter().for_each(|&to| world.inject(me, to, message));
    world.wait(2 * world.delay + 10);
    let reply = |(from, message)| match message {
        Message::Reply { serial: SERIAL, round, vouch, body } if round == wanted => {
            Some((from, (vouch, body)))
        }
        _ => None,
    };
    std::mem::take(&mut world.inbox).into_iter().filter_map(reply).collect()
}

impl Desk {
    /// Makes a key of signers. It plays the places whose vote keys it has read. With named, it writes this key on
    /// the card, and may also add it to the last request.
    pub fn key<R: Root>(
        world: &mut World<R>,
        term: &Term,
        terms: Terms,
        signers: &[usize],
        named: Option<(Vec<u8>, bool)>,
    ) -> Option<(Desk, Papers)> {
        let (me, n) = (terms.coordinator, term.size());
        let setup = Setup::new([1; 32], &[1; 64]);
        let short = Nilas::new(&setup, term.committee(), &term.domain(), signers.len())?;
        let (mine, asked): (Vec<usize>, Vec<usize>) = signers.iter().partition(|i| term.read.contains(i));
        let top = asked.iter().map(|&i| term.tips[i].height).min().unwrap_or(0);
        let invite =
            Message::Invite { serial: SERIAL, slot: (top + (n - me) as u64) / n as u64, keep: vec![] };
        let (mut offers, mut own) = (ask(world, me, &asked, &invite, 0), BTreeMap::new());
        for i in mine {
            let (run, offer) = short.offer(i, &seed::fixed("offer", i as u64));
            own.insert(i, run);
            offers.insert(i, (None, offer));
        }
        let offers: Option<Vec<_>> = signers.iter().map(|i| Some(offers.get(i)?.1.clone())).collect();
        let (lead, open) = short.lead(signers, &terms.encode(), &offers?, &[4; 64]).ok()?;
        let mut desk = Desk { me, signers: signers.to_vec(), own, short, lead, round: 0 };
        let (Step::Send(finish), _) = desk.step(world, 0, open, &[])? else { return None };
        let more = named.as_ref().filter(|(_, told)| *told).map_or(&[][..], |(key, _)| key);
        let (_, mut vouches) = desk.step(world, 0, finish, more)?;
        let key = named.map(|(key, _)| key).or(desk.short.public(&desk.lead))?;
        let made = Card { terms, members: n, signers: signers.to_vec(), key };
        vouches
            .extend(term.stolen(&desk.short.vouch(&made)).into_iter().filter(|(i, _)| signers.contains(i)));
        let certificates = [(Form::Vouched, listed(n, n, &vouches))].into();
        Some((desk, Papers { card: made.encode()?, certificates }))
    }

    /// One round. The nodes get the request with more bytes at its end.
    fn step<R: Root>(
        &mut self,
        world: &mut World<R>,
        height: u64,
        request: Vec<u8>,
        more: &[u8],
    ) -> Option<(Step, Signatures)> {
        self.round += 1;
        let asked: Vec<usize> = self.signers.iter().copied().filter(|i| !self.own.contains_key(i)).collect();
        let message =
            Message::Request { serial: SERIAL, round: self.round, height, body: [&request, more].concat() };
        let mut replies = ask(world, self.me, &asked, &message, self.round);
        for (i, run) in &mut self.own {
            let coins = seed::fixed("step", 128 * self.round + *i as u64);
            replies.insert(*i, (None, self.short.serve(run, &request, &coins)?));
        }
        let bodies: Option<Vec<_>> = self.signers.iter().map(|i| Some(replies.get(i)?.1.clone())).collect();
        let vouches = replies.into_iter().filter_map(|(i, (vouch, _))| Some((i, vouch?))).collect();
        Some((self.short.step(&mut self.lead, &bodies?), vouches))
    }

    /// Asks for a signature on this header, in as many attempts as members serve.
    pub fn sign<R: Root>(&mut self, world: &mut World<R>, header: &Header) -> Option<Vec<u8>> {
        loop {
            let coins = seed::fixed("salt", self.round);
            let reveal = self.short.sign(&mut self.lead, &on_header(&header.digest()), &coins)?;
            let (Step::Send(answer), _) = self.step(world, header.height, reveal, &[])? else { return None };
            match self.step(world, header.height, answer, &[])?.0 {
                Step::Signed(signature) => return Some(signature),
                Step::Missed => {}
                _ => return None,
            }
        }
    }
}

/// A session of the root with from as its coordinator. The thief serves the places in parts itself, and leaves out
/// the requests that kept names.
pub fn session<R: Root>(
    world: &mut World<R>,
    from: usize,
    parts: &mut BTreeMap<usize, R>,
    (window, ask, job): (u64, &Message, &Job),
    kept: impl Fn(usize, &[u8]) -> bool,
) -> Progress {
    let nodes: Vec<usize> = (0..world.n).filter(|to| !parts.contains_key(to)).collect();
    nodes.iter().for_each(|&to| world.inject(from, to, ask));
    let silent: Vec<usize> = nodes.iter().copied().filter(|&i| world.nodes[i].is_none()).collect();
    let others = parts[&from].others().into_iter().map(|id| world.ids.iter().position(|i| *i == id).unwrap());
    let peers: Vec<usize> = world.members.iter().copied().chain(others).collect();
    let place = |machine: usize| peers.iter().position(|peer| *peer == machine);
    let barred: Vec<usize> = silent.into_iter().filter_map(place).collect();
    let mut progress = parts.get_mut(&from).unwrap().start(job, &barred, &[1; 64]);
    for step in 0.. {
        let Progress::Send(requests) = progress else { break };
        world.inbox.clear();
        let mut replies = Vec::new();
        for (to, body) in requests.into_iter().filter(|(to, body)| !kept(peers[*to], body)) {
            match parts.get_mut(&peers[to]) {
                Some(part) => {
                    replies.extend(part.serve(place(from).unwrap(), &body, job, &[step; 64]).map(|r| (to, r)))
                }
                None => world.inject(from, peers[to], &Message::RootRequest { window, body }),
            }
        }
        world.wait(2 * world.delay + 10);
        for (sender, message) in std::mem::take(&mut world.inbox) {
            if let (Message::RootReply { body, .. }, Some(at)) = (message, place(sender)) {
                replies.push((at, body));
            }
        }
        progress = Progress::Wait;
        for (at, body) in replies {
            if let Progress::Wait = progress {
                progress = parts.get_mut(&from).unwrap().take(at, &body, &[step; 64]);
            }
        }
    }
    progress
}

/// The shares in a stored state of the root: 72 bytes, then items with a tag and a length.
fn shares(state: &[u8]) -> Vec<Share> {
    let (mut at, mut out) = (72, Vec::new());
    while at < state.len() {
        let end = at + 9 + u64::from_be_bytes(state[at + 1..at + 9].try_into().unwrap()) as usize;
        out.extend(Share::read(&state[at + 9..end]));
        at = end;
    }
    out
}

/// The value at 0 of the polynomial through these shares of s1.
fn at_zero(shares: &[&Share]) -> [Poly; 5] {
    let x = |share: &Share| Fq::from_i64(share.index.into());
    let weight = |a: &Share| {
        shares.iter().filter(|b| b.index != a.index).fold(Fq::ONE, |w, b| w * x(b) * (x(b) - x(a)).inv())
    };
    let weights: Vec<Fq> = shares.iter().map(|share| weight(share)).collect();
    let value =
        |at: usize| shares.iter().zip(&weights).fold(Fq::ZERO, |sum, (s, w)| sum + *w * s.mod_q[at]).value();
    std::array::from_fn(|k| std::array::from_fn(|i| value(256 * k + i)))
}

/// A signature on message under the root key that stock verifiers take, made from these stored states alone.
pub fn root_signature(states: &[Vec<u8>], key: &[u8], message: &[u8]) -> Option<Vec<u8>> {
    let all: Vec<Share> = states.iter().flat_map(|state| shares(state)).collect();
    let names: BTreeSet<_> = all.iter().map(|share| share.public.name).collect();
    names.into_iter().find_map(|name| {
        let one: Vec<&Share> = all.iter().filter(|share| share.public.name == name).collect();
        sign::sign(key, &at_zero(&one), message)
            .filter(|signature| stock::verifies(key, b"", message, signature))
    })
}
