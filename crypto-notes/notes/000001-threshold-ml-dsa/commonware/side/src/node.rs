//! One validator's side signer in one term, with no input or output of its own.

use crate::card::{self, Card, endorsement, on_header};
use crate::engine::{Engine, Scheme};
use crate::ext::{self, Done, Work};
use crate::keeper::{BATCHED, Keeper, listed, root_message};
use crate::lead::Made;
use crate::signer::{Coins, Root, Said, Seed, Voter};
use crate::view::{Budget, Config, Io, Out, Rooting, View, by_key, place, sooner, spend};
use crate::wire::{Form, Message};
use chain_core::committee::{Committee, quorum};
use chain_core::{Digest, bytes::same};
use std::collections::{BTreeMap, BTreeSet};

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
    /// The certificate of each form.
    certificates: Vec<Option<Vec<u8>>>,
}

impl Held {
    fn has(&self, form: Form) -> bool {
        self.certificates[form.number()].is_some()
    }
}

/// A batch of cards with a list of endorsements or a signature of the root.
type Batch = (Vec<Digest>, Vec<u8>);

pub struct Node<S: Scheme, V: Voter, R: Root> {
    view: View,
    voter: V,
    me: Digest,
    engine: S::Engine,
    keeper: Keeper<R>,
    root_key: Option<Vec<u8>>,
    cards: BTreeMap<Digest, Held>,
    /// Cards that are tested and that are served for each peer, and apart from these the cards of batches.
    taken: BTreeMap<usize, Budget>,
    taken_in_batch: BTreeMap<usize, Budget>,
    served: BTreeMap<usize, Budget>,
    served_in_batch: BTreeMap<usize, Budget>,
    notices: BTreeMap<Digest, Budget>,
    repairs: BTreeMap<Digest, Budget>,
    tests: BTreeMap<usize, Budget>,
    /// A signature from each peer that waits for its card, or for its header to be final here.
    orphans: BTreeMap<usize, Message>,
    /// The newest heights whose signatures were reported.
    reported: BTreeSet<u64>,
    /// For endorsements and for the root's signature: the first batch, or the last that certified a card.
    endorsed: Option<Batch>,
    rooted: Option<Batch>,
    turned: bool,
}

/// The digests of the members' identities.
fn ids(committee: &Committee) -> Vec<Digest> {
    let (members, mut out) = (committee.members(), Vec::new());
    for i in 0..members.len() {
        out.push(members[i].id);
    }
    out
}

/// Whether the part of the root, if there is one, has this public key.
fn belongs(root: &Option<impl Root>, key: &Option<Vec<u8>>) -> bool {
    match (root, key) {
        (Some(root), Some(key)) => same(&root.public(), key),
        (Some(_), None) => false,
        (None, _) => true,
    }
}

/// Whether a message draws on its sender's budget TESTS.
fn tested(message: &Message) -> bool {
    use Message::{Endorse, Enrol, RootSigned, Signed};
    matches!(message, Endorse { .. } | Enrol { .. } | RootSigned { .. } | Signed { .. })
}

/// Whether a message is for the part that makes keys and signs.
fn for_engine(message: &Message) -> bool {
    use Message::{Invite, Opening, Piece, Refuse, Reply, Request};
    matches!(
        message,
        Invite { .. } | Request { .. } | Opening { .. } | Refuse { .. } | Reply { .. } | Piece { .. }
    )
}

fn at_height(message: &Message, height: u64) -> bool {
    matches!(message, Message::Signed { height: at, .. } if *at == height)
}

fn under_card(message: &Message, digest: &Digest) -> bool {
    matches!(message, Message::Signed { card, .. } if same(card, digest))
}

/// Whether both are signatures, and equal.
fn same_signature(a: &Message, b: &Message) -> bool {
    match (a, b) {
        (
            Message::Signed { height, header, card, signature },
            Message::Signed { height: height_b, header: header_b, card: card_b, signature: signature_b },
        ) => {
            *height == *height_b
                && same(header, header_b)
                && same(card, card_b)
                && same(signature, signature_b)
        }
        _ => false,
    }
}

fn copy(batch: &Option<Batch>) -> Option<Batch> {
    let batch = batch.as_ref()?;
    Some((batch.0.clone(), batch.1.clone()))
}

/// The number of counts above zero.
fn positive(counts: &[usize]) -> usize {
    let mut count = 0;
    for i in 0..counts.len() {
        count += usize::from(counts[i] > 0);
    }
    count
}

/// A card that lacks a certificate.
struct Open {
    digest: Digest,
    owner: usize,
    generation: u64,
    since: u64,
}

/// The first cards of each owner in `order` that fit a batch, and the count of open cards of each owner.
fn batched(n: usize, open: &[Open], order: &[usize]) -> (Vec<usize>, Vec<usize>) {
    let (mut kept, mut counts) = (Vec::new(), vec![0; n]);
    for k in 0..order.len() {
        let owner = open[order[k]].owner;
        counts[owner] += 1;
        if counts[owner] <= BATCHED {
            kept.push(order[k]);
        }
    }
    (kept, counts)
}

/// The time at which the first card of a generation up to `near` came.
fn first_due(open: &[Open], kept: &[usize], near: u64) -> Option<u64> {
    let mut first = None;
    for k in 0..kept.len() {
        if open[kept[k]].generation <= near {
            first = sooner(first, Some(open[kept[k]].since));
        }
    }
    first
}

fn digests(open: &[Open], kept: &[usize]) -> Vec<Digest> {
    let mut out = Vec::new();
    for k in 0..kept.len() {
        out.push(open[kept[k]].digest);
    }
    out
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
        rng: impl Coins,
    ) -> Result<Self, Option<R>> {
        let n = voter.committee().size();
        if !config.fits(n) || !belongs(&root, &root_key) {
            return Err(root);
        }
        let view = View::new(config, *voter.domain(), n, opened, height);
        let mut io = Io::new(&me, Vec::new(), 0, rng);
        let Some(engine) = S::Engine::new(setup, &view, &voter, &mut io) else {
            return Err(root);
        };
        if let Some(root) = &mut root {
            root.enter(opened == 0, &view.domain, &ids(voter.committee()), &me);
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
            taken_in_batch: BTreeMap::new(),
            served: BTreeMap::new(),
            served_in_batch: BTreeMap::new(),
            notices: BTreeMap::new(),
            repairs: BTreeMap::new(),
            tests: BTreeMap::new(),
            orphans: BTreeMap::new(),
            reported: BTreeSet::new(),
            endorsed: None,
            rooted: None,
            turned: false,
        })
    }

    /// Ends the term. All runs are dropped, and the part of the root comes back.
    pub fn close(self) -> Option<R> {
        self.keeper.root
    }

    /// The encapsulation keys that the chain lists for a term.
    pub fn listed(&mut self, domain: &Digest, opened: u64, keys: &[Vec<u8>], own: Option<&Seed>) {
        if let Some(root) = &mut self.keeper.root {
            root.listed(domain, opened, keys, own);
        }
    }

    /// The domain of the term.
    pub fn domain(&self) -> &Digest {
        &self.view.domain
    }

    /// The members, then the other holders of the root key.
    pub fn peers(&self) -> Vec<Digest> {
        let mut peers = ids(self.voter.committee());
        if let Some(root) = &self.keeper.root {
            peers.extend_from_slice(&root.others());
        }
        peers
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
        sooner(self.engine.deadline(), self.keeper.deadline())
    }

    /// The passing of time.
    pub fn tick(&mut self, now: u64, rng: impl Coins) -> Vec<Out> {
        self.engine.expire(&self.view, now);
        let io = Io::new(&self.me, self.peers(), now, rng);
        self.settle(io)
    }

    /// A long computation that is due. Its result goes to [`Node::done`].
    pub fn work(&mut self) -> Option<Work> {
        self.engine.work()
    }

    /// The result of a long computation.
    pub fn done(&mut self, done: Done, now: u64, rng: impl Coins) -> Vec<Out> {
        let mut io = Io::new(&self.me, self.peers(), now, rng);
        self.engine.done(&self.view, &self.voter, done, &mut io);
        self.settle(io)
    }

    /// A replay of a failed run of the root, which runs beside other work. Its result goes to [`Node::found`].
    pub fn replay(&mut self) -> Option<Work> {
        self.keeper.replay()
    }

    /// The result of a replay.
    pub fn found(&mut self, done: Done, now: u64, rng: impl Coins) -> Vec<Out> {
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
        rng: impl Coins,
    ) -> Vec<Out> {
        let mut io = Io::new(&self.me, self.peers(), now, rng);
        if height > self.view.top && same(domain, &self.view.domain) {
            self.view.push(height, header);
            self.drop_old_cards();
            self.engine.expire(&self.view, now);
            self.engine.finalized(&self.view, &self.voter, height, header, &mut io);
            let due = self.orphans_at(height);
            self.signed_all(due, &mut io);
        }
        self.settle(io)
    }

    fn drop_old_cards(&mut self) {
        let oldest = self.view.oldest();
        for (digest, held) in std::mem::take(&mut self.cards) {
            if held.card.terms.generation >= oldest {
                self.cards.insert(digest, held);
            }
        }
    }

    /// Takes out the waiting signatures on this height.
    fn orphans_at(&mut self, height: u64) -> Vec<(usize, Message)> {
        let mut due = Vec::new();
        for (peer, message) in std::mem::take(&mut self.orphans) {
            if at_height(&message, height) {
                due.push((peer, message));
            } else {
                self.orphans.insert(peer, message);
            }
        }
        due
    }

    /// Takes out the waiting signature of `from`, and those under this card.
    fn orphans_of(&mut self, from: usize, digest: &Digest) -> Vec<(usize, Message)> {
        let mut due = Vec::new();
        for (peer, message) in std::mem::take(&mut self.orphans) {
            if peer == from || under_card(&message, digest) {
                due.push((peer, message));
            } else {
                self.orphans.insert(peer, message);
            }
        }
        due
    }

    fn signed_all(&mut self, due: Vec<(usize, Message)>, io: &mut Io<impl Coins>) {
        for (peer, message) in due {
            self.signed(peer, message, io);
        }
    }

    /// A message from the peer with the identity `from`.
    pub fn message(&mut self, from: &Digest, input: &[u8], now: u64, rng: impl Coins) -> Vec<Out> {
        self.engine.expire(&self.view, now);
        let peers = self.peers();
        let number = place(&peers, from);
        let mut io = Io::new(&self.me, peers, now, rng);
        match (number, Message::decode(&self.view.domain, input)) {
            (_, Some(Message::Notice { body })) => self.notice(*from, &body, &mut io),
            (_, Some(Message::Repair { body })) => self.mend(*from, &body, &mut io),
            (Some(number), Some(message)) => self.handle(number, message, &mut io),
            _ => {}
        }
        self.settle(io)
    }

    /// Handles the node's messages to itself, and plans until nothing is left to do.
    fn settle(&mut self, mut io: Io<impl Coins>) -> Vec<Out> {
        let mut more = true;
        while more {
            more = self.turn(&mut io);
        }
        // After a fault in signing, nothing is sent or reported that a share may have shaped.
        if self.voter.mark().is_set() {
            io.out.retain(|out| matches!(out, Out::Released));
        }
        io.out
    }

    /// Handles the oldest message to the node itself, or else plans. It is false once nothing is left.
    fn turn(&mut self, io: &mut Io<impl Coins>) -> bool {
        if !io.own.is_empty() {
            let message = io.own.remove(0);
            if let Some(me) = io.me {
                self.handle(me, message, io);
                return true;
            }
        }
        self.engine.plan(&self.view, io);
        let (barred, pending) = (self.engine.barred(), self.pending(io.now));
        self.keeper.plan(&self.view, &self.voter, pending, &barred, io);
        !io.own.is_empty()
    }

    fn handle(&mut self, from: usize, message: Message, io: &mut Io<impl Coins>) {
        if tested(&message) && !spend(&mut self.tests, from, self.view.slot(0), TESTS) {
            return;
        }
        if for_engine(&message) {
            if from < self.view.n {
                let made = self.engine.handle(&self.view, &self.voter, from, message, io);
                self.publish(made, io);
            }
            return;
        }
        match message {
            Message::Card { form, card, certificate } => self.card(from, form, card, certificate, io),
            Message::Want { card } => self.want(from, card, io),
            Message::RootSigned { cards, signature } => self.root_signed(cards, signature, io),
            Message::Notice { body } => self.notice(self.me, &body, io),
            Message::Signed { height, header, card, signature } => {
                self.signed(from, Message::Signed { height, header, card, signature }, io);
            }
            message => self.keep(from, message, io),
        }
    }

    /// Sends what the coordinator has made.
    fn publish(&self, made: Option<Made>, io: &mut Io<impl Coins>) {
        match made {
            Some(Made::Card { card, vouches }) => {
                let message = Message::Card { form: Form::Vouched, card, certificate: vouches };
                io.send_first(self.view.n, message);
            }
            Some(Made::Signed { height, header, card, signature }) => {
                let message = Message::Signed { height, header, card, signature };
                if self.view.config.spread {
                    io.send_first(self.view.n, message);
                } else if let Some(me) = self.voter.me()
                    && me < self.view.n
                {
                    io.send(&[me], message);
                }
            }
            None => {}
        }
    }

    /// A message on batches and on the jobs of the root.
    fn keep(&mut self, from: usize, message: Message, io: &mut Io<impl Coins>) {
        let sealed = self.keeper.handle(&self.view, &self.voter, &self.cards, from, message, io);
        if self.view.config.endorse
            && let Some((cards, list)) = sealed
        {
            self.batch(Form::Endorsed, cards, list, io);
        }
    }

    fn mend(&mut self, from: Digest, body: &[u8], io: &mut Io<impl Coins>) {
        let window = self.view.window().0;
        if let Some(root) = &mut self.keeper.root
            && spend(&mut self.repairs, from, window, NOTICES)
            && let Some(body) = root.mend(&from, body, window, &io.seed())
        {
            io.tell(from, Message::Repair { body });
        }
    }

    fn notice(&mut self, from: Digest, body: &[u8], io: &mut Io<impl Coins>) {
        match self.hear(from, body) {
            Some(Said::Back(body)) => io.tell(from, Message::Notice { body }),
            Some(Said::All(body)) => {
                self.keeper.greet_soon(self.view.window().0);
                io.send_all(Message::Notice { body });
                io.renumber(&self.me, self.peers());
            }
            None => {}
        }
    }

    /// What the part of the root says to a notice within the sender's budget.
    fn hear(&mut self, from: Digest, body: &[u8]) -> Option<Said> {
        let window = self.view.window().0;
        match &mut self.keeper.root {
            Some(root) if spend(&mut self.notices, from, window, NOTICES) => root.notice(&from, body),
            _ => None,
        }
    }

    /// Notes the arrival of a card that is held. It is true if the card has this certificate.
    fn known(&mut self, from: usize, form: Form, digest: &Digest, now: u64) -> bool {
        match self.cards.get_mut(digest) {
            Some(held) => {
                // The arrival from the owner is a use, also if another peer was first.
                if held.used == 0 && held.card.terms.coordinator == from {
                    held.used = now;
                }
                held.has(form)
            }
            None => false,
        }
    }

    /// A peer has a budget of tests in N heights, and one in a window for the cards of its batch.
    fn may_test(&mut self, from: usize, digest: &Digest) -> bool {
        if self.keeper.awaits(from, digest) {
            spend(&mut self.taken_in_batch, from, self.view.window().0, (BATCHED * self.view.n) as u32)
        } else {
            spend(&mut self.taken, from, self.view.slot(0), 3 * self.view.config.offers)
        }
    }

    fn card(
        &mut self,
        from: usize,
        form: Form,
        bytes: Vec<u8>,
        certificate: Vec<u8>,
        io: &mut Io<impl Coins>,
    ) {
        let digest = card::digest(&bytes);
        if self.known(from, form, &digest, io.now) || !self.may_test(from, &digest) {
            return;
        }
        match form {
            Form::Vouched => self.vouched(from, digest, bytes, certificate, io),
            _ => {
                if self.shows(form, &bytes, &certificate) {
                    self.certified(digest, form, certificate, io);
                }
            }
        }
    }

    /// Whether `certificate` shows the card in a batch that a quorum has endorsed or the root has signed.
    fn shows(&self, form: Form, bytes: &[u8], certificate: &[u8]) -> bool {
        match (form, &self.root_key, card::batch_of(bytes, certificate)) {
            (Form::Endorsed, _, Some((batch, at))) => {
                listed(&self.voter, &endorsement(&batch), quorum(self.view.n), &certificate[at..]).is_some()
            }
            (Form::Rooted, Some(key), Some((batch, at))) => ext::verify(key, &batch, &certificate[at..]),
            _ => false,
        }
    }

    /// Whether the card fits the term and its vouches pass.
    fn fits(&self, card: &Card, digest: &Digest, vouches: &[u8]) -> bool {
        let owner = card.terms.coordinator;
        if card.members != self.view.n || !self.view.admits(owner, &card.terms) || owner >= self.view.n {
            return false;
        }
        let body = self.engine.vouch(card, digest);
        match listed(&self.voter, &body, S::Engine::vouches(&self.view), vouches) {
            Some(who) => S::Engine::fits(card, &who),
            None => false,
        }
    }

    /// Whether this node's own work holds the card.
    fn busy(&self, digest: &Digest) -> bool {
        self.keeper.offers(digest) || self.engine.leads(digest)
    }

    /// The number of cards of `owner` that this node's own work does not hold, and the one among them that
    /// was used last the longest ago.
    fn free(&self, owner: usize) -> (usize, Option<(u64, Digest)>) {
        let (mut count, mut oldest) = (0, None);
        for (digest, held) in &self.cards {
            if held.card.terms.coordinator == owner && !self.busy(digest) {
                count += 1;
                oldest = older(oldest, held.used, digest);
            }
        }
        (count, oldest)
    }

    /// Whether a signature from this peer waits that passes under `card`.
    fn serves(&self, from: usize, card: &Card) -> bool {
        match self.orphans.get(&from) {
            Some(waits) => self.passes(card, waits),
            None => false,
        }
    }

    fn vouched(
        &mut self,
        from: usize,
        digest: Digest,
        bytes: Vec<u8>,
        vouches: Vec<u8>,
        io: &mut Io<impl Coins>,
    ) {
        let Some(card) = Card::decode(&bytes) else {
            return;
        };
        if !self.fits(&card, &digest, &vouches) {
            return;
        }
        self.keeper.passed(&digest);
        if !self.make_room(from, &card) {
            return;
        }
        let used = if from == card.terms.coordinator { io.now } else { 0 };
        self.cards.insert(digest, Held { card, bytes, since: io.now, used, certificates: vec![None; 3] });
        self.certified(digest, Form::Vouched, vouches, io);
        if let Some((cards, tail)) = copy(&self.endorsed) {
            self.batch(Form::Endorsed, cards, tail, io);
        }
        if let Some((cards, tail)) = copy(&self.rooted) {
            self.batch(Form::Rooted, cards, tail, io);
        }
        let due = self.orphans_of(from, &digest);
        self.signed_all(due, io);
    }

    /// A card comes past the cap from its owner, or with a signature that waits for it. It pushes out
    /// the card that was used last the longest ago, and none that this node's own work holds.
    fn make_room(&mut self, from: usize, card: &Card) -> bool {
        let owner = card.terms.coordinator;
        let (count, oldest) = self.free(owner);
        if count < CARDS {
            return true;
        }
        if from != owner && !self.serves(from, card) {
            return false;
        }
        if let Some((_, oldest)) = oldest {
            self.cards.remove(&oldest);
        }
        true
    }

    /// Keeps and reports a certificate that has passed.
    fn certified(&mut self, digest: Digest, form: Form, certificate: Vec<u8>, io: &mut Io<impl Coins>) {
        if let Some(held) = self.cards.get_mut(&digest) {
            let new = !held.has(form);
            held.certificates[form.number()] = Some(certificate.clone());
            if new {
                io.out.push(Out::Card { form, digest, card: held.bytes.clone(), certificate });
            }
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

    fn signed(&mut self, from: usize, message: Message, io: &mut Io<impl Coins>) {
        let (height, header, card) = match &message {
            Message::Signed { height, header, card, .. } => (*height, *header, *card),
            _ => return,
        };
        if height > self.view.top {
            self.orphans.insert(from, message);
            return;
        }
        if self.reported.contains(&height) || !self.view.holds(height, &header) {
            return;
        }
        match self.cards.get(&card) {
            Some(held) => {
                if self.passes(&held.card, &message) {
                    self.report(message, io);
                }
            }
            None => self.orphan(from, card, message, io),
        }
    }

    /// Whether this signature from this peer waits already.
    fn waits(&self, from: usize, message: &Message) -> bool {
        match self.orphans.get(&from) {
            Some(waits) => same_signature(waits, message),
            None => false,
        }
    }

    /// Keeps a signature whose card is lacking, and asks for the card unless this signature waits already.
    fn orphan(&mut self, from: usize, card: Digest, message: Message, io: &mut Io<impl Coins>) {
        let repeated = self.waits(from, &message);
        self.orphans.insert(from, message);
        if !repeated {
            io.send(&[from], Message::Want { card });
        }
    }

    fn report(&mut self, message: Message, io: &mut Io<impl Coins>) {
        if let Message::Signed { height, header, card, signature } = message {
            if let Some(held) = self.cards.get_mut(&card) {
                held.used = io.now;
            }
            self.reported.insert(height);
            self.reported =
                self.reported.split_off(&(self.view.top + 1).saturating_sub(2 * self.view.n as u64));
            io.out.push(Out::Signed { height, header, card, signature });
        }
    }

    /// A peer gets 2N replies in a window for cards of this node's open batch, and one other in N heights.
    fn want(&mut self, from: usize, card: Digest, io: &mut Io<impl Coins>) {
        if !self.cards.contains_key(&card) {
            return;
        }
        let due = if self.keeper.offers(&card) {
            spend(&mut self.served_in_batch, from, self.view.window().0, (BATCHED * self.view.n) as u32)
        } else {
            spend(&mut self.served, from, self.view.slot(0), 1)
        };
        if due && let Some(held) = self.cards.get(&card) {
            show(held, from, io);
        }
    }

    /// The form of certificate that this node can bring to a batch of cards.
    fn brings(&self) -> Option<Form> {
        match &self.keeper.root {
            Some(_) => Some(Form::Rooted),
            None => self.view.config.endorse.then_some(Form::Endorsed),
        }
    }

    /// The cards that lack this form, and their places with those that were used last first.
    fn open(&self, form: Form) -> (Vec<Open>, Vec<usize>) {
        let (mut open, mut pairs) = (Vec::new(), Vec::new());
        for (digest, held) in &self.cards {
            if !held.has(form) {
                let (owner, generation) = (held.card.terms.coordinator, held.card.terms.generation);
                pairs.push((u64::MAX - held.used, open.len()));
                open.push(Open { digest: *digest, owner, generation, since: held.since });
            }
        }
        (open, by_key(pairs))
    }

    /// The batch that lacks a certificate which this node can bring, once its cards have waited for
    /// each other.
    fn pending(&self, now: u64) -> Option<Vec<Digest>> {
        if self.keeper.root.is_some() && self.view.config.rooting == Rooting::Turns {
            return if self.turned { None } else { Some(Vec::new()) };
        }
        let (open, order) = self.open(self.brings()?);
        let (kept, counts) = batched(self.view.n, &open, &order);
        // Cards of a generation that is still far off wait for the others. While most keys are certified,
        // the few new ones wait longer for each other.
        let near = self.view.generation(self.view.top + 2 * self.view.config.window);
        let waiting = positive(&counts);
        let gather = self.view.config.gather.saturating_mul(if 2 * waiting > self.view.n { 1 } else { 5 });
        let waited = match first_due(&open, &kept, near) {
            Some(first) => now >= first.saturating_add(gather),
            None => false,
        };
        if waiting == self.view.n || waited { Some(digests(&open, &kept)) } else { None }
    }

    fn root_signed(&mut self, cards: Vec<Digest>, signature: Vec<u8>, io: &mut Io<impl Coins>) {
        let passes = match (&self.root_key, root_message(&self.view, &cards)) {
            (Some(key), Some(message)) => ext::verify(key, &message, &signature),
            _ => false,
        };
        if !passes {
            return;
        }
        if self.view.config.rooting == Rooting::Turns && !self.turned {
            self.turned = true;
            io.out.push(Out::Turn { header: self.view.domain, signature: signature.clone() });
        }
        self.batch(Form::Rooted, cards, signature, io);
    }

    /// Whether the card is held and lacks this form.
    fn lacks(&self, digest: &Digest, form: Form) -> bool {
        match self.cards.get(digest) {
            Some(held) => !held.has(form),
            None => false,
        }
    }

    /// Certifies the card at `index` of a batch, if it is held and lacks this form.
    fn certify(
        &mut self,
        form: Form,
        cards: &[Digest],
        index: usize,
        tail: &[u8],
        io: &mut Io<impl Coins>,
    ) -> bool {
        if self.lacks(&cards[index], form)
            && let Some(certificate) = card::certificate(cards, index, tail)
        {
            self.certified(cards[index], form, certificate, io);
            return true;
        }
        false
    }

    /// Certifies the cards of a batch that are held and lack this form. A batch that does so, or is the
    /// first of its form, is kept for cards that come later.
    fn batch(&mut self, form: Form, cards: Vec<Digest>, tail: Vec<u8>, io: &mut Io<impl Coins>) {
        let endorsed = form == Form::Endorsed;
        let mut keep = if endorsed { self.endorsed.is_none() } else { self.rooted.is_none() };
        for index in 0..cards.len() {
            keep |= self.certify(form, &cards, index, &tail, io);
        }
        if keep && endorsed {
            self.endorsed = Some((cards, tail));
        } else if keep {
            self.rooted = Some((cards, tail));
        }
    }
}

/// The card that was used the longest ago, where cards come in the order of their digests.
fn older(oldest: Option<(u64, Digest)>, used: u64, digest: &Digest) -> Option<(u64, Digest)> {
    match oldest {
        Some((at, _)) if at <= used => oldest,
        _ => Some((used, *digest)),
    }
}

/// Sends a card with each of its certificates.
fn show(held: &Held, to: usize, io: &mut Io<impl Coins>) {
    for number in 0..held.certificates.len() {
        if let Some(certificate) = &held.certificates[number] {
            let (card, certificate) = (held.bytes.clone(), certificate.clone());
            io.send(&[to], Message::Card { form: Form::at(number), card, certificate });
        }
    }
}
