//! One validator's side signer in one term, with no input or output of its own.

use crate::alt::card::{self, Card, endorsement, on_header};
use crate::alt::engine::{Done, Engine, Scheme, Work};
use crate::alt::ext;
use crate::alt::keeper::{BATCHED, Keeper, listed, root_message};
use crate::alt::lead::Made;
use crate::alt::signer::{Root, Said, Seed, Voter};
use crate::alt::view::{Budget, Config, Io, Out, Rooting, View};
use crate::alt::wire::{Form, Message};
use chain_core::{Digest, committee::quorum};
use rand_core::CryptoRng;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::Ordering::SeqCst;

/// Cards that are kept for each coordinator.
const CARDS: usize = 4;
/// Notices of the root, and messages of repairs, that are read in a window, for each sender.
const NOTICES: u32 = 6;
/// Signatures of a peer that are tested in N heights, beside those of cards.
const TESTS: u32 = 16;

/// A card whose vouches have passed here.
struct Held {
    card: Card,
    bytes: Vec<u8>,
    /// The time at which the card came, and at which its owner sent it or it last served.
    since: u64,
    used: u64,
    certificates: BTreeMap<Form, Vec<u8>>,
}

pub struct Node<S: Scheme, V: Voter, R: Root> {
    view: View,
    voter: V,
    me: Digest,
    engine: S::Engine,
    keeper: Keeper<R>,
    root_key: Option<Vec<u8>>,
    cards: BTreeMap<Digest, Held>,
    taken: BTreeMap<(usize, bool), Budget>,
    served: BTreeMap<(usize, bool), Budget>,
    notices: BTreeMap<Digest, Budget>,
    repairs: BTreeMap<Digest, Budget>,
    tests: BTreeMap<usize, Budget>,
    /// A signature from each peer that waits for its card, or for its header to be final here.
    orphans: BTreeMap<usize, Message>,
    /// The newest heights whose signatures were reported.
    reported: BTreeSet<u64>,
    /// For endorsements and for the root's signature: the first batch, or the last that certified a card.
    batches: BTreeMap<Form, (Vec<Digest>, Vec<u8>)>,
    turned: bool,
}

impl<S: Scheme, V: Voter, R: Root> Node<S, V, R> {
    /// The node with the identity `me` in the term of `voter`, which the turn at height `opened` began.
    /// Its newest final header has `height`. `root` is its part of the root, and `root_key` the root's
    /// public key.
    pub fn new(
        config: Config,
        setup: &S::Setup,
        voter: V,
        me: Digest,
        opened: u64,
        height: u64,
        mut root: Option<R>,
        root_key: Option<Vec<u8>>,
        rng: &mut impl CryptoRng,
    ) -> Result<Self, Option<R>> {
        let n = voter.committee().size();
        if !config.fits(n) || root.as_ref().is_some_and(|root| Some(root.public()) != root_key) {
            return Err(root);
        }
        let view = View::new(config, *voter.domain(), n, opened, height);
        let mut io = Io::new(&me, Vec::new(), 0, rng);
        let Some(engine) = S::Engine::new(setup, &view, &voter, &mut io) else {
            return Err(root);
        };
        if let Some(root) = &mut root {
            let members: Vec<Digest> = voter.committee().members().iter().map(|member| member.id).collect();
            root.enter(opened == 0, &view.domain, &members, &me);
        }
        Ok(Self {
            engine,
            keeper: Keeper::new(root, &view),
            view,
            voter,
            me,
            root_key,
            cards: BTreeMap::new(),
            taken: BTreeMap::new(),
            served: BTreeMap::new(),
            notices: BTreeMap::new(),
            repairs: BTreeMap::new(),
            tests: BTreeMap::new(),
            orphans: BTreeMap::new(),
            reported: BTreeSet::new(),
            batches: BTreeMap::new(),
            turned: false,
        })
    }

    /// Ends the term. All runs are dropped, and the part of the root comes back.
    pub fn close(self) -> Option<R> {
        self.keeper.root
    }

    /// The encapsulation keys that the chain lists for a term.
    pub fn listed(&mut self, domain: &Digest, opened: u64, keys: &[Vec<u8>], own: Option<&Seed>) {
        self.keeper.root.iter_mut().for_each(|root| root.listed(domain, opened, keys, own));
    }

    /// The domain of the term.
    pub fn domain(&self) -> &Digest {
        &self.view.domain
    }

    /// The members, then the other holders of the root key.
    pub fn peers(&self) -> Vec<Digest> {
        let members = self.voter.committee().members().iter().map(|member| member.id);
        members.chain(self.keeper.root.iter().flat_map(Root::others)).collect()
    }

    /// The number of runs and of cards in memory.
    pub fn load(&self) -> (usize, usize) {
        (self.engine.runs(), self.cards.len())
    }

    /// The members whom this node has found to send false replies.
    pub fn barred(&self) -> Vec<usize> {
        self.engine.barred()
    }

    /// A time by which [`Node::tick`] is due. Erasures and some waits also need ticks at a steady rate.
    pub fn deadline(&self) -> Option<u64> {
        self.engine.deadline().into_iter().chain(self.keeper.deadline()).min()
    }

    /// The passing of time.
    pub fn tick(&mut self, now: u64, rng: &mut impl CryptoRng) -> Vec<Out> {
        self.engine.expire(&self.view, now);
        let io = Io::new(&self.me, self.peers(), now, rng);
        self.settle(io)
    }

    /// A long computation that is due. Its result goes to [`Node::done`].
    pub fn work(&mut self) -> Option<Work> {
        self.engine.work()
    }

    /// The result of a long computation.
    pub fn done(&mut self, done: Done, now: u64, rng: &mut impl CryptoRng) -> Vec<Out> {
        let mut io = Io::new(&self.me, self.peers(), now, rng);
        self.engine.done(&self.view, &self.voter, done, &mut io);
        self.settle(io)
    }

    /// A replay of a failed run of the root, which runs beside other work. Its result goes to [`Node::found`].
    pub fn replay(&mut self) -> Option<Work> {
        self.keeper.replay()
    }

    /// The result of a replay.
    pub fn found(&mut self, done: Done, now: u64, rng: &mut impl CryptoRng) -> Vec<Out> {
        let mut io = Io::new(&self.me, self.peers(), now, rng);
        self.keeper.found(&self.view, done, &mut io);
        self.settle(io)
    }

    /// A header that this node's own consensus holds as final. Headers come in ascending order.
    pub fn finalized(
        &mut self,
        height: u64,
        header: Digest,
        domain: &Digest,
        now: u64,
        rng: &mut impl CryptoRng,
    ) -> Vec<Out> {
        let mut io = Io::new(&self.me, self.peers(), now, rng);
        if height > self.view.top && domain == &self.view.domain {
            self.view.push(height, header);
            let oldest = self.view.oldest();
            self.cards.retain(|_, held| held.card.terms.generation >= oldest);
            self.engine.expire(&self.view, now);
            self.engine.finalized(&self.view, &self.voter, height, header, &mut io);
            let due =
                |_: &usize, m: &mut Message| matches!(m, Message::Signed { height: at, .. } if *at == height);
            for (from, message) in self.orphans.extract_if(.., due).collect::<Vec<_>>() {
                self.signed(from, message, &mut io);
            }
        }
        self.settle(io)
    }

    /// A message from the peer with the identity `from`.
    pub fn message(&mut self, from: &Digest, input: &[u8], now: u64, rng: &mut impl CryptoRng) -> Vec<Out> {
        self.engine.expire(&self.view, now);
        let peers = self.peers();
        let (id, from) = (*from, peers.iter().position(|peer| peer == from));
        let mut io = Io::new(&self.me, peers, now, rng);
        match (from, Message::decode(&self.view.domain, input)) {
            (_, Some(Message::Notice { body })) => self.notice(id, &body, &mut io),
            (_, Some(Message::Repair { body })) => self.mend(id, &body, &mut io),
            (Some(from), Some(message)) => self.handle(from, message, &mut io),
            _ => {}
        }
        self.settle(io)
    }

    /// Handles the node's messages to itself, and plans until nothing is left to do.
    fn settle(&mut self, mut io: Io) -> Vec<Out> {
        loop {
            while let (Some(me), Some(message)) = (io.me, io.own.pop_front()) {
                self.handle(me, message, &mut io);
            }
            self.engine.plan(&self.view, &mut io);
            let (barred, pending) = (self.engine.barred(), self.pending(io.now));
            self.keeper.plan(&self.view, &self.voter, pending, &barred, &mut io);
            if io.own.is_empty() {
                // After a fault in signing, nothing is sent or reported that a share may have shaped.
                if self.voter.mark().load(SeqCst) {
                    io.out.retain(|out| matches!(out, Out::Released));
                }
                return io.out;
            }
        }
    }

    fn handle(&mut self, from: usize, message: Message, io: &mut Io) {
        use Message::{Endorse, Enrol, RootSigned, Signed};
        let (view, voter) = (&self.view, &self.voter);
        if matches!(message, Endorse { .. } | Enrol { .. } | RootSigned { .. } | Signed { .. })
            && !self.tests.entry(from).or_default().take(view.slot(0), TESTS)
        {
            return;
        }
        match message {
            Message::Invite { .. }
            | Message::Request { .. }
            | Message::Opening { .. }
            | Message::Refuse { .. }
            | Message::Reply { .. }
            | Message::Piece { .. } => {
                let made = (from < view.n).then(|| self.engine.handle(view, voter, from, message, io));
                match made.flatten() {
                    Some(Made::Card { card, vouches }) => {
                        io.send(0..view.n, Message::Card { form: Form::Vouched, card, certificate: vouches });
                    }
                    Some(Made::Signed { height, header, card, signature }) => {
                        let to = (0..view.n).filter(|i| view.config.spread || voter.me() == Some(*i));
                        io.send(to, Message::Signed { height, header, card, signature });
                    }
                    None => {}
                }
            }
            Message::Card { form, card, certificate } => self.card(from, form, card, certificate, io),
            message @ Message::Signed { .. } => self.signed(from, message, io),
            Message::Want { card } => self.want(from, card, io),
            Message::RootSigned { cards, signature } => self.root_signed(cards, signature, io),
            Message::Notice { body } => self.notice(self.me, &body, io),
            message => {
                let held = |card: &Digest| self.cards.contains_key(card);
                let sealed = self.keeper.handle(view, voter, held, from, message, io);
                if let Some((cards, list)) = sealed.filter(|_| view.config.endorse) {
                    self.batch(Form::Endorsed, cards, list, io);
                }
            }
        }
    }

    fn mend(&mut self, from: Digest, body: &[u8], io: &mut Io) {
        if let Some(root) = &mut self.keeper.root
            && self.repairs.entry(from).or_default().take(self.view.window().0, NOTICES)
            && let Some(body) = root.mend(&from, body, self.view.window().0, &io.seed())
        {
            io.out.push(Out::Send(vec![from], Message::Repair { body }));
        }
    }

    fn notice(&mut self, from: Digest, body: &[u8], io: &mut Io) {
        if let Some(root) = &mut self.keeper.root
            && self.notices.entry(from).or_default().take(self.view.window().0, NOTICES)
        {
            match root.notice(&from, body) {
                Some(Said::Back(body)) => io.out.push(Out::Send(vec![from], Message::Notice { body })),
                Some(Said::All(body)) => {
                    self.keeper.greet_soon(self.view.window().0);
                    io.send_all(Message::Notice { body });
                    io.renumber(&self.me, self.peers());
                }
                None => {}
            }
        }
    }

    fn card(&mut self, from: usize, form: Form, bytes: Vec<u8>, certificate: Vec<u8>, io: &mut Io) {
        let digest = card::digest(&bytes);
        if let Some(held) = self.cards.get_mut(&digest) {
            // The arrival from the owner is a use, also if another peer was first.
            if held.used == 0 && held.card.terms.coordinator == from {
                held.used = io.now;
            }
            if held.certificates.contains_key(&form) {
                return;
            }
        }
        // A peer has a budget of tests in N heights, and one in a window for the cards of its batch.
        let awaited = self.keeper.awaits(from, &digest);
        let (counter, full) = if awaited {
            (self.view.window().0, (BATCHED * self.view.n) as u32)
        } else {
            (self.view.slot(0), 3 * self.view.config.offers)
        };
        if !self.taken.entry((from, awaited)).or_default().take(counter, full) {
            return;
        }
        match form {
            Form::Vouched => self.vouched(from, digest, bytes, certificate, io),
            Form::Endorsed => {
                if let Some((batch, at)) = card::batch_of(&bytes, &certificate)
                    && listed(&self.voter, &endorsement(&batch), quorum(self.view.n), &certificate[at..])
                        .is_some()
                {
                    self.certified(digest, form, certificate, io);
                }
            }
            Form::Rooted => {
                if self.root_key.as_ref().is_some_and(|key| card::rooted(key, &bytes, &certificate)) {
                    self.certified(digest, form, certificate, io);
                }
            }
        }
    }

    fn vouched(&mut self, from: usize, digest: Digest, bytes: Vec<u8>, vouches: Vec<u8>, io: &mut Io) {
        let Some(card) = Card::decode(&bytes) else {
            return;
        };
        let owner = card.terms.coordinator;
        if card.members != self.view.n
            || !self.view.admits(owner, &card.terms)
            || owner >= self.view.n
            || listed(
                &self.voter,
                &self.engine.vouch(&card, &digest),
                S::Engine::vouches(&self.view),
                &vouches,
            )
            .is_none_or(|who| !S::Engine::fits(&card, &who))
        {
            return;
        }
        // A card comes past the cap from its owner, or with a signature that waits for it. It pushes out
        // the card that was used last the longest ago, and none that this node's own work holds.
        self.keeper.passed(&digest);
        let free = |d: &Digest| !self.keeper.offers(d) && !self.engine.leads(d);
        let own = self.cards.iter().filter(|(d, held)| held.card.terms.coordinator == owner && free(d));
        let own: Vec<(u64, Digest)> = own.map(|(d, held)| (held.used, *d)).collect();
        let serves = |waits: &Message| self.passes(&card, waits);
        if own.len() >= CARDS && from != owner && !self.orphans.get(&from).is_some_and(serves) {
            return;
        }
        if let Some((_, oldest)) = own.iter().min().filter(|_| own.len() >= CARDS) {
            self.cards.remove(oldest);
        }
        let used = if from == owner { io.now } else { 0 };
        self.cards.insert(digest, Held { card, bytes, since: io.now, used, certificates: BTreeMap::new() });
        self.certified(digest, Form::Vouched, vouches, io);
        for (form, (cards, tail)) in self.batches.clone() {
            self.batch(form, cards, tail, io);
        }
        let waits = |peer: &usize, message: &mut Message| {
            *peer == from || matches!(message, Message::Signed { card, .. } if *card == digest)
        };
        for (peer, message) in self.orphans.extract_if(.., waits).collect::<Vec<_>>() {
            self.signed(peer, message, io);
        }
    }

    /// Keeps and reports a certificate that has passed.
    fn certified(&mut self, digest: Digest, form: Form, certificate: Vec<u8>, io: &mut Io) {
        if let Some(held) = self.cards.get_mut(&digest)
            && held.certificates.insert(form, certificate.clone()).is_none()
        {
            io.out.push(Out::Card { form, digest, card: held.bytes.clone(), certificate });
        }
    }

    /// Whether this is a signature under the key of `card`, within its terms, on a header that is final here.
    fn passes(&self, card: &Card, message: &Message) -> bool {
        let Message::Signed { height, header, signature, .. } = message else {
            return false;
        };
        self.view.holds(*height, header)
            && card.terms.cover(self.view.n, self.view.config.slots, *height, &self.view.domain)
            && ext::verify(&card.key, &on_header(header), signature)
    }

    fn signed(&mut self, from: usize, message: Message, io: &mut Io) {
        let Message::Signed { height, header, card, signature } = &message else {
            return;
        };
        if *height > self.view.top {
            self.orphans.insert(from, message);
            return;
        }
        if self.reported.contains(height) || !self.view.holds(*height, header) {
            return;
        }
        let Some(held) = self.cards.get(card) else {
            if self.orphans.insert(from, message.clone()).as_ref() != Some(&message) {
                io.send([from], Message::Want { card: *card });
            }
            return;
        };
        if self.passes(&held.card, &message) {
            self.cards.entry(*card).and_modify(|held| held.used = io.now);
            self.reported.insert(*height);
            self.reported.retain(|height| height + 2 * self.view.n as u64 > self.view.top);
            let signature = signature.clone();
            io.out.push(Out::Signed { height: *height, header: *header, card: *card, signature });
        }
    }

    /// A peer gets 2N replies in a window for cards of this node's open batch, and one other in N heights.
    fn want(&mut self, from: usize, card: Digest, io: &mut Io) {
        let Some(held) = self.cards.get(&card) else {
            return;
        };
        let batched = self.keeper.offers(&card);
        let (counter, full) = if batched {
            (self.view.window().0, (BATCHED * self.view.n) as u32)
        } else {
            (self.view.slot(0), 1)
        };
        if self.served.entry((from, batched)).or_default().take(counter, full) {
            for (form, certificate) in &held.certificates {
                let (card, certificate) = (held.bytes.clone(), certificate.clone());
                io.send([from], Message::Card { form: *form, card, certificate });
            }
        }
    }

    /// The batch that lacks a certificate which this node can bring, once its cards have waited for
    /// each other.
    fn pending(&self, now: u64) -> Option<Vec<Digest>> {
        let form = match (&self.keeper.root, self.view.config.rooting) {
            (Some(_), Rooting::Turns) => return (!self.turned).then(Vec::new),
            (Some(_), Rooting::Cards) => Form::Rooted,
            (None, _) => self.view.config.endorse.then_some(Form::Endorsed)?,
        };
        let mut open: Vec<(&Digest, &Held)> =
            self.cards.iter().filter(|(_, held)| !held.certificates.contains_key(&form)).collect();
        open.sort_by_key(|(_, held)| std::cmp::Reverse(held.used));
        let mut counts = vec![0; self.view.n];
        open.retain(|(_, held)| {
            counts[held.card.terms.coordinator] += 1;
            counts[held.card.terms.coordinator] <= BATCHED
        });
        // Cards of a generation that is still far off wait for the others. While most keys are certified,
        // the few new ones wait longer for each other.
        let near = self.view.generation(self.view.top + 2 * self.view.config.window);
        let due = open.iter().filter(|(_, held)| held.card.terms.generation <= near);
        let first = due.map(|(_, held)| held.since).min();
        let waiting = counts.iter().filter(|count| **count > 0).count();
        let gather = self.view.config.gather.saturating_mul(if 2 * waiting > self.view.n { 1 } else { 5 });
        (waiting == self.view.n || first.is_some_and(|first| now >= first.saturating_add(gather)))
            .then(|| open.iter().map(|(d, _)| **d).collect())
    }

    fn root_signed(&mut self, cards: Vec<Digest>, signature: Vec<u8>, io: &mut Io) {
        let (Some(key), Some(message)) = (&self.root_key, root_message(&self.view, &cards)) else {
            return;
        };
        if !ext::verify(key, &message, &signature) {
            return;
        }
        if self.view.config.rooting == Rooting::Turns && !std::mem::replace(&mut self.turned, true) {
            io.out.push(Out::Turn { header: self.view.domain, signature: signature.clone() });
        }
        self.batch(Form::Rooted, cards, signature, io);
    }

    /// Certifies the cards of a batch that are held and lack this form. A batch that does so, or is the
    /// first of its form, is kept for cards that come later.
    fn batch(&mut self, form: Form, cards: Vec<Digest>, tail: Vec<u8>, io: &mut Io) {
        let mut keep = !self.batches.contains_key(&form);
        for (index, digest) in cards.iter().enumerate() {
            if self.cards.get(digest).is_some_and(|held| !held.certificates.contains_key(&form))
                && let Some(certificate) = card::certificate(&cards, index, &tail)
            {
                keep = true;
                self.certified(*digest, form, certificate, io);
            }
        }
        if keep {
            self.batches.insert(form, (cards, tail));
        }
    }
}
