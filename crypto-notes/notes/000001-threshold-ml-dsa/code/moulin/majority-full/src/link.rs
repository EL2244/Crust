//! Each party's side of the rules common to every run: rounds, the transcript hash, echoes, run keys, pads,
//! the commit point, disclosure on End and the complaint. It follows section 2 of specs/moulin-majority.md, with the
//! commit point of section 5 and the party's duties of section 9.
use core::hint::black_box;
use core::ops::Range;
use std::sync::Arc;

use crate::field::Scalar;
use crate::hash::{Digest, Stream, draws_into, g_under, hash, prf};
use crate::packed::deal::PackedDeals;
use crate::quorum::{Quorum, Side};
use crate::secret::Secret;
use crate::task::Task;
use crate::wire::{Field, Name, Route, TAG, Vector, common_form, fits, len, senders};
use crate::{End, Test, check, holds};

pub mod line;
mod received;

pub use line::{Line, Port, Stand, Steps};
pub use received::Received;

/// A reply of the coordinator to one party. Pass it whole to the run or signing session that waits for it,
/// and cap its length first.
#[derive(Clone, Debug, Default)]
pub struct Reply {
    /// The common part, which all parties receive and which updates the transcript hash.
    pub common: Arc<Vec<u8>>,
    /// The private part for this party.
    pub private: Vec<u8>,
    /// The number of the round that this reply closes, counted from 1 in each run and in each signing
    /// session. The transport carries it.
    pub round: usize,
}

/// What a party's run gives in a round: its message, or None if it has no field there. `Signer::step` then
/// gives the empty message.
pub type Sent = Option<Vec<u8>>;

/// What a party receives: a reply, or None for the coordinator's End.
pub type Got = Option<Reply>;

/// The pairwise keys of a stored share in the order of party indices, or of a run in the order of its places,
/// with unused bytes at the party's own index or place.
pub type PairKeys = Arc<Secret<Vec<u8>>>;

/// The pairwise keys of a stored share among S, by place, with zero bytes at the places of new parties.
pub fn placed(keys: PairKeys, quorum: &Quorum) -> Secret<Vec<u8>> {
    let mut placed = Secret::new(vec![0; PAIR_KEY * quorum.len()]);
    let count = if quorum.old.len() < quorum.len() { quorum.old.len() } else { quorum.len() };
    let mut k = 0;
    while k < count {
        let party = quorum.old[k] as usize;
        placed[PAIR_KEY * k..][..PAIR_KEY].copy_from_slice(&keys[PAIR_KEY * (party - 1)..][..PAIR_KEY]);
        k += 1;
    }
    placed
}

/// A party's entry in one field. A message may never leave, as on a failed source, so its entries are wiped.
type Entry = Secret<Vec<u8>>;

/// A party's side of one chain of transcript hashes, in a run or a signing session.
pub struct Link {
    /// The port and the process through which every effect of the run goes.
    pub line: Line,
    /// The parties of the run, and this party's place among them.
    pub quorum: Arc<Quorum>,
    pub place: usize,
    /// The pairwise keys by place.
    pub keys: PairKeys,
    pub rid: Digest,
    pub digest: Digest,
    /// The number of the round whose message comes next, counted from 1 in each run and signing session.
    pub round: usize,
    /// The run keys by place, with unused bytes where no stream is shared, and a rounding party's dither
    /// seeds. Both are erased at the commit point.
    run_keys: Secret<Vec<u8>>,
    seeds: Secret<Vec<u8>>,
    /// One of the modes below, held in a full word so that no byte is unused.
    mode: u64,
    /// The ledger of key generation or resharing: one bit for each check that has passed.
    passed: u64,
    /// The deals of a packed batch. The coordinator's replays of its parties share them, since all form them
    /// alike from the parties and the attempts. Every other run forms its own.
    deals: Option<Arc<PackedDeals>>,
}

/// The run refuses End, accepts End and discloses, or is the coordinator's replay of a party on the secrets
/// that it disclosed.
const CLOSED: u64 = 0;
const DISCLOSES: u64 = 1;
const REPLAYS: u64 = 2;

/// The bytes of a run key and of a dither seed.
pub const RUN_KEY: usize = 64;

/// The bytes of the hash of a run key or a seed, which a party sends the coordinator. It is longer than the
/// secret so that it fixes the secret.
pub const TOLD: usize = 192;

/// The bytes of a pairwise key.
pub const PAIR_KEY: usize = 64;

/// The hashes that bind the run keys of the party at this place, in order of rising partner.
pub fn key_hashes(rid: &Digest, quorum: &Quorum, place: usize, keys: &[u8]) -> Vec<u8> {
    let partners = quorum.partners(place);
    let mut hashes = Vec::with_capacity(TOLD * keys.len() / RUN_KEY);
    let mut k = 0;
    while k < partners.len() && RUN_KEY * k < keys.len() {
        let [low, high] = lower_first(place, partners[k]);
        let told =
            g_under(block(keys, k), "key", &[rid, &quorum.wide(low), &quorum.wide(high)]).bytes::<TOLD>();
        hashes.extend_from_slice(&told);
        k += 1;
    }
    hashes
}

/// Block k of a row of run keys, which is short if the row ends inside it.
fn block(keys: &[u8], k: usize) -> &[u8] {
    let end = if keys.len() - RUN_KEY * k < RUN_KEY { keys.len() } else { RUN_KEY * (k + 1) };
    &keys[RUN_KEY * k..end]
}

/// Two places, the lower first.
fn lower_first(place: usize, other: usize) -> [usize; 2] {
    if place < other { [place, other] } else { [other, place] }
}

impl Link {
    /// The link of a run before its first round. In key generation and resharing, the pairwise key exchange
    /// sets the keys that it makes once that round ends.
    pub fn new(line: Line, quorum: Arc<Quorum>, place: usize, keys: PairKeys) -> Self {
        let (run_keys, seeds) = Default::default();
        Self {
            line,
            quorum,
            place,
            keys,
            rid: [0; 64],
            digest: [0; 64],
            round: 1,
            run_keys,
            seeds,
            mode: CLOSED,
            passed: 0,
            deals: None,
        }
    }

    /// The deals of a packed batch that the coordinator's replay gave this link, if any.
    pub fn deals(&self) -> Option<Arc<PackedDeals>> {
        self.deals.clone()
    }

    /// The coordinator's replay of a party of a batch, on the run keys that the party disclosed. It holds no
    /// pairwise key, so it forms and tests no tag and cannot pass the commit point. It panics unless the keys
    /// are whole, which `Inquiry::take` has tested on the length of the disclosure.
    pub fn replaying(
        line: Line,
        quorum: Arc<Quorum>,
        place: usize,
        disclosed: &[u8],
        deals: Option<Arc<PackedDeals>>,
    ) -> Self {
        let mut link = Self { mode: REPLAYS, deals, ..Self::new(line, quorum, place, Arc::default()) };
        link.run_keys = Secret::new(vec![0; RUN_KEY * link.quorum.len()]);
        let partners = link.quorum.partners(place);
        let mut k = 0;
        while k < partners.len() && RUN_KEY * k < disclosed.len() {
            link.run_keys[RUN_KEY * partners[k]..][..RUN_KEY].copy_from_slice(block(disclosed, k));
            k += 1;
        }
        link
    }

    /// Derives the run keys from the pairwise keys, once rid is set and all pairwise keys are in place. A
    /// replay keeps its disclosed keys.
    pub fn key_run(&mut self) {
        if self.mode == REPLAYS {
            return;
        }
        let mut keys = Secret::new(vec![0; RUN_KEY * self.quorum.len()]);
        let partners = self.quorum.partners(self.place);
        let mut k = 0;
        while k < partners.len() {
            let other = partners[k];
            let [low, high] = lower_first(self.place, other);
            let (low, high) = (self.quorum.part(low), self.quorum.part(high));
            let key = &mut keys[RUN_KEY * other..][..RUN_KEY];
            clearing!(prf(self.key(other), "run", &[&self.rid, &low, &high]).fill(key));
            k += 1;
        }
        self.run_keys = keys;
    }

    /// The run keys in one row, by rising place of the other party, or nothing once they are erased.
    fn own_run_keys(&self) -> Secret<Vec<u8>> {
        let mut keys = Secret::new(Vec::new());
        if self.run_keys.is_empty() {
            return keys;
        }
        let partners = self.quorum.partners(self.place);
        let mut k = 0;
        while k < partners.len() {
            keys.extend_from_slice(self.run_key(partners[k]));
            k += 1;
        }
        keys
    }

    /// The hashes of this party's run keys.
    pub fn key_hashes(&self) -> Vec<u8> {
        clearing!(key_hashes(&self.rid, &self.quorum, self.place, &self.own_run_keys()))
    }

    /// Keeps a batch's dither seeds. From now until the commit point the run accepts End and discloses.
    pub fn may_disclose(&mut self, seeds: Secret<Vec<u8>>) {
        assert!(
            self.quorum.kind.is_batch() && self.round == 2,
            "a batch alone discloses, once its rid is formed"
        );
        self.seeds = seeds;
        if self.mode == CLOSED {
            self.mode = DISCLOSES;
        }
    }

    /// Seed number c of a rounding party.
    pub fn seed(&self, c: usize) -> &[u8] {
        &self.seeds[RUN_KEY * c..][..RUN_KEY]
    }

    /// The commit point. It erases the run keys and seeds before the tags of the echo *committed* are formed,
    /// after which the run accepts no End, and it returns once those tags pass Test::EchoTag. In a packed
    /// batch the signers then go on among W alone.
    pub async fn commit(&mut self) -> Result<(), End> {
        self.close()?;
        let before = self.digest;
        let received =
            self.exchange(crate::packed::commit::committed(&self.quorum), vec![Vec::new()]).await?;
        // The tags are tested again, since if the tag test were skipped the key would enter while another
        // party could still disclose.
        let tagged = clearing!(anew!(self.committed_tags(&received, &before)));
        crate::guard::hold(tagged);
        if self.quorum.kind == crate::task::Kind::Packed {
            self.quorum = Arc::new(crate::packed::commit::kept(&self.quorum));
        }
        Ok(())
    }

    /// The commit point at a helper of a packed batch: the same erasure, and then the echo *committed* as the
    /// helper's last message, which has no reply. The helper's run ends with it, and it keeps no output.
    pub fn commit_last(&mut self) -> Result<Vec<u8>, End> {
        self.close()?;
        Ok(self.last(&crate::packed::commit::committed(&self.quorum), vec![Vec::new()]))
    }

    /// Erases the run keys and the seeds, so that the run accepts End no more. A replay cannot do this.
    fn close(&mut self) -> Result<(), End> {
        if self.mode == REPLAYS {
            return Err(End::NoRun);
        }
        (self.mode, self.run_keys, self.seeds) = (CLOSED, Secret::default(), Secret::default());
        // The state is read back, since a disclosure after the key's entry would give away the mask of the
        // key.
        let committed = black_box(&*self);
        crate::guard::hold(
            committed.mode == CLOSED && committed.run_keys.is_empty() && committed.seeds.is_empty(),
        );
        Ok(())
    }

    /// Whether the tag of the echo *committed* from each other party that sent it is valid on the transcript
    /// hash before the round.
    fn committed_tags(&self, received: &Received, before: &Digest) -> bool {
        // All of S sends this echo, helpers too, and the tag test checked their tags in this order.
        let (senders, own) =
            (others(self.quorum.places(received.field(0).from), self.place), self.quorum.part(self.place));
        let (mut all, mut k) = (true, 0);
        while k < senders.len() {
            let i = senders[k];
            all &= same(
                &tag_of(self.key(i), &Name::Committed.bytes(), &self.quorum.part(i), &own, before, &[]),
                received.tag(0, k),
            );
            k += 1;
        }
        all
    }

    /// Erases the run keys of a run that has no commit point, once its deal is read.
    pub fn drop_run_keys(&mut self) {
        self.run_keys = Secret::default();
    }

    /// The first round of a run, whose first field lists the nonces. Its reply fixes rid and starts the
    /// transcript hash.
    pub async fn open(
        &mut self,
        task: &Task,
        fields: Vec<Field>,
        data: Vec<Vec<u8>>,
    ) -> Result<Received, End> {
        let received = self.trade(fields, data).await?;
        self.rid = task.rid(received.common(0));
        (self.digest, self.round) = (received.digest(&self.rid), 2);
        Ok(received)
    }

    /// What the link of a signing session takes over from this link.
    pub fn base(&self) -> Base {
        Base {
            quorum: self.quorum.clone(),
            place: self.place,
            keys: self.keys.clone(),
            rid: self.rid,
            digest: self.digest,
        }
    }

    /// One round, with one entry of data for each field. An echo's entry is its value x, and a direct field's
    /// entry holds what goes to each other party in turn.
    pub async fn exchange(&mut self, fields: Vec<Field>, data: Vec<Vec<u8>>) -> Result<Received, End> {
        let received = self.trade(fields, data).await?;
        (self.digest, self.round) = (received.digest(&self.digest), self.round + 1);
        Ok(received)
    }

    /// Enters the outcome of a check in the ledger, beside the early return that ends the run on it.
    pub fn note(&mut self, check: u32, outcome: Result<(), End>) -> Result<(), End> {
        self.passed |= black_box(outcome.is_ok() as u64) << check;
        outcome
    }

    /// Ends the run unless the ledger holds exactly these checks. Only a machine fault leads here, and the
    /// run ends as on a failed source.
    pub fn owes(&self, checks: &[u32]) -> Result<(), End> {
        let (mut owed, mut k) = (0u64, 0);
        while k < checks.len() {
            owed |= 1 << checks[k];
            k += 1;
        }
        if black_box(self.passed) == owed { Ok(()) } else { Err(End::Source) }
    }

    /// The party's last message, which has no reply.
    pub fn last(&self, fields: &[Field], data: Vec<Vec<u8>>) -> Vec<u8> {
        self.form(fields, entries(data)).0
    }

    /// The message of a round, and the entries that the reply lists back, with their field numbers. A replay
    /// sends no tags.
    fn form(&self, fields: &[Field], data: Vec<Entry>) -> (Vec<u8>, Vec<(usize, Entry)>) {
        let (me, quorum) = (self.place, &*self.quorum);
        let (mut length, mut i) = (0, 0);
        while i < fields.len() {
            let untagged = if self.mode == REPLAYS { fields[i].tags_in(quorum, me) } else { 0 };
            length += len(&fields[i].sent_in(quorum, me)) - untagged;
            i += 1;
        }
        let (mut message, mut listed) = (Secret::new(Vec::with_capacity(length)), Vec::new());
        assert!(fields.len() == data.len(), "a message has one entry for each field");
        i = 0;
        while i < fields.len() {
            let (field, entry) = (&fields[i], &data[i]);
            if field.sends(quorum, me) {
                opened_slice!(entry);
                message.extend_from_slice(entry);
                if let (Some(name), false) = (tag_name(field.route()), self.mode == REPLAYS) {
                    let tags: Entry = clearing!(self.tags_out(field, name, entry));
                    message.extend_from_slice(&tags);
                }
                if is_listed(field.route()) {
                    listed.push(i);
                }
            }
            i += 1;
        }
        assert!(message.len() == length, "a message has the length that its fields name");
        (core::mem::take(&mut *message), take_listed(data, &listed))
    }

    /// The tags that this party sends with its entry of an echo or of the first round of OpenLong, one for
    /// each other tester, rising. In the first round of OpenLong it tags the row of values that goes to each
    /// tester.
    fn tags_out(&self, field: &Field, name: Name, entry: &[u8]) -> Entry {
        let (testers, me, quorum) = (self.testers(field), self.place, &*self.quorum);
        let mut tags = Secret::new(Vec::with_capacity(TAG * testers.len()));
        let mut k = 0;
        if is_spread(field.route()) {
            let (rows, each) = (field.spread(quorum, entry), field.symbols(quorum).len());
            while k < testers.len() {
                let j = testers[k];
                tags.extend_from_slice(&self.tag(name, &field.named, me, j, &rows[each * j..][..each]));
                k += 1;
            }
        } else {
            while k < testers.len() {
                tags.extend_from_slice(&self.tag(name, &field.named, me, testers[k], entry));
                k += 1;
            }
        }
        tags
    }

    async fn trade(&mut self, fields: Vec<Field>, data: Vec<Vec<u8>>) -> Result<Received, End> {
        let quorum = self.quorum.clone();
        let (me, quorum) = (self.place, &*quorum);
        let (message, listed) = self.form(&fields, entries(data));
        let sending = quorum.places(senders(&fields));
        let sent = if sending.start <= me && me < sending.end { Some(message) } else { None };
        let reply = self.wait(sent).await?;
        let mut private: Vec<Vector> = Vec::new();
        let mut i = 0;
        while i < fields.len() {
            if self.mode != REPLAYS || !is_echo(fields[i].route()) {
                private.extend_from_slice(&fields[i].private_in(quorum, me));
            }
            i += 1;
        }
        in_range(
            fits(&common_form(&fields, quorum), &reply.common) && clearing!(fits(&private, &reply.private)),
        )?;
        let received = Received::at(fields, reply, me, self.quorum.clone());
        let (mut agree, mut k) = (true, 0);
        while k < listed.len() {
            agree = agree && received.entry(listed[k].0, me) == &listed[k].1[..];
            k += 1;
        }
        check(Test::OwnEntry, agree)?;
        if self.mode != REPLAYS {
            k = 0;
            while k < received.count() {
                self.test_tags(&received, k)?;
                k += 1;
            }
        }
        Ok(received)
    }

    /// Sends a message and waits for its reply. End ends the run. The run discloses its seeds and run keys
    /// only if it is a batch between rid and the commit point, and otherwise fails Test::EndAllowed.
    async fn wait(&mut self, message: Sent) -> Result<Reply, End> {
        if let Some(reply) = self.line.trade(message).await? {
            return Ok(reply);
        }
        check(Test::EndAllowed, self.mode == DISCLOSES)?;
        let mut disclosed: Entry = Secret::new(Vec::new());
        disclosed.extend_from_slice(&self.seeds);
        disclosed.extend_from_slice(&self.own_run_keys());
        self.line.leave(Some(core::mem::take(&mut *disclosed)));
        Err(End::Disclosed)
    }

    /// The tag test Test::EchoTag on an echo or the first round of OpenLong. In a batch a failure leaves a
    /// complaint that names the first party whose tag is false.
    fn test_tags(&mut self, received: &Received, i: usize) -> Result<(), End> {
        let (me, field) = (self.place, received.field(i));
        let name = match tag_name(field.route()) {
            Some(name) => name,
            None => return Ok(()),
        };
        if !field.takes(&self.quorum, me) {
            return Ok(());
        }
        let senders = others(self.quorum.places(field.from), me);
        let tested = clearing!(self.tags_in(received, i, name, &senders));
        let (mut all, mut k) = (true, 0);
        while k < tested.len() {
            all &= tested[k];
            k += 1;
        }
        if holds(Test::EchoTag, all) {
            return Ok(());
        }
        // A batch complains of the first party whose tag is false.
        if self.quorum.kind.is_batch() {
            k = 0;
            while k < tested.len() && tested[k] {
                k += 1;
            }
            let complaint =
                if k < tested.len() { Some(Vec::from([self.quorum.point(senders[k])])) } else { None };
            self.line.leave(complaint);
        }
        Err(End::Failed(Test::EchoTag))
    }

    /// Whether the tag that each sender gave this party in field i is valid, in sender order. An echo tags
    /// the sender's listed entry, and the first round of OpenLong tags the values that the sender sent this
    /// party directly.
    fn tags_in(&self, received: &Received, i: usize, name: Name, senders: &[usize]) -> Vec<bool> {
        let echo = is_echo(received.field(i).route());
        let mut tested = Vec::with_capacity(senders.len());
        let mut k = 0;
        while k < senders.len() {
            let x = if echo { received.entry(i, senders[k]) } else { received.direct(i, k) };
            let one = same(
                &self.tag(name, &received.field(i).named, senders[k], self.place, x),
                received.tag(i, k),
            );
            tested.push(one);
            k += 1;
        }
        tested
    }

    /// The places that test an echo, except this party's, rising.
    fn testers(&self, field: &Field) -> Vec<usize> {
        others(field.takers(&self.quorum), self.place)
    }

    /// This party's index in its committee, which is also its Shamir point.
    pub fn party(&self) -> u8 {
        self.quorum.point(self.place)
    }

    fn key(&self, other: usize) -> &[u8] {
        &self.keys[PAIR_KEY * other..][..PAIR_KEY]
    }

    /// The tag of an echo from place i to place j, one of which is this party's. Its label is the route's
    /// name followed by the field's further bytes.
    fn tag(&self, name: Name, more: &[u8], i: usize, j: usize, x: &[u8]) -> [u8; TAG] {
        let other = if i == self.place { j } else { i };
        let mut named = name.bytes();
        named.extend_from_slice(more);
        tag_of(self.key(other), &named, &self.quorum.part(i), &self.quorum.part(j), &self.digest, x)
    }

    fn run_key(&self, other: usize) -> &[u8] {
        // In a packed batch all parties of S deal, so each pair of S shares a run key, as `Quorum::partners`
        // says.
        let packed = matches!(self.quorum.kind, crate::task::Kind::Packed);
        let dealt = self.quorum.is_dealer(self.place) || self.quorum.is_dealer(other);
        assert!(packed || dealt, "the two parties share a run key");
        &self.run_keys[RUN_KEY * other..][..RUN_KEY]
    }

    /// The stream of places i and j, one of which is this party's, expanded from their run key under a label
    /// and further bytes.
    pub fn stream_of(&self, label: &str, i: usize, j: usize, more: &[u8]) -> Stream {
        let other = if i == self.place { j } else { i };
        let (first, second) = (self.quorum.wide(i), self.quorum.wide(j));
        g_under(self.run_key(other), label, &[&first, &second, more])
    }

    /// The same stream with two further parts.
    pub fn stream_of_two(&self, label: &str, i: usize, j: usize, more: &[u8], last: &[u8]) -> Stream {
        let other = if i == self.place { j } else { i };
        let (first, second) = (self.quorum.wide(i), self.quorum.wide(j));
        g_under(self.run_key(other), label, &[&first, &second, more, last])
    }

    /// The stream of a pad that this place shares with another place of its side: from their run key before
    /// the commit point, or from their pairwise key and the modulus after it. A run pad reads no modulus, so
    /// each label and number serves one field.
    fn pad_stream(&self, label: &str, pad: &Pad, other: usize) -> Stream {
        let [low, high] = lower_first(self.place, other);
        match pad {
            Pad::Run(number) => self.stream_of(label, low, high, number),
            Pad::Pair(modulus) => {
                let (low, high) = (self.quorum.part(low), self.quorum.part(high));
                prf(self.key(other), "pad", &[&self.rid, &low, &high, modulus])
            }
        }
    }

    /// Adds the streams that this place shares with each other place of a side where its place is the lower,
    /// and subtracts them where it is the higher. So the pads of a side cancel in the coordinator's sum if
    /// their inputs agree.
    fn add_pad<F: Scalar>(&self, side: Side, values: &mut [F], label: &str, pad: &Pad) {
        let places = self.quorum.places(side);
        assert!(places.start <= self.place && self.place < places.end, "a party pads among its own side");
        let others = others(places, self.place);
        // The next round's message is built on this stack and moved into the run's frame with its unused
        // bytes, so the streams must leave nothing there.
        clearing!(self.add_pads(values, label, pad, &others))
    }

    /// Reads the streams of the pad four at a time, side by side, since pads are long.
    fn add_pads<F: Scalar>(&self, values: &mut [F], label: &str, pad: &Pad, others: &[usize]) {
        let mut first = 0;
        while first < others.len() {
            let last = if others.len() - first < 4 { others.len() } else { first + 4 };
            // The signs sit beside the streams and are wiped like them, so that no freed block holds a part
            // of this step.
            let (mut streams, mut adds) =
                (Vec::with_capacity(last - first), Secret::new(Vec::with_capacity(last - first)));
            let mut k = first;
            while k < last {
                streams.push(self.pad_stream(label, pad, others[k]));
                adds.push(self.place < others[k]);
                k += 1;
            }
            let count = values.len();
            draws_into(streams, count, values, &[0; 4][..last - first], &adds);
            first = last;
        }
    }

    /// Adds a pad under the run keys, which serve before the commit point.
    pub fn pad_run<F: Scalar>(&self, label: &str, number: usize, side: Side, values: &mut [F]) {
        self.add_pad(side, values, label, &Pad::Run((number as u16).to_le_bytes()));
    }

    /// Adds the pad over S under the pairwise keys, which key generation and resharing read once for each
    /// modulus.
    pub fn pad<F: Scalar>(&self, values: &mut [F]) {
        self.add_pad(Side::Old, values, "pad", &Pad::Pair(F::MODULUS.to_le_bytes()));
    }
}

/// What the link of a signing session takes over from the link of its batch: the parties, the pairwise keys,
/// rid and the transcript hash so far.
#[derive(Clone)]
pub struct Base {
    quorum: Arc<Quorum>,
    place: usize,
    keys: PairKeys,
    pub rid: Digest,
    digest: Digest,
}

impl Base {
    /// The base of a signing session on these attempts and this message: the same parties and keys, and a new
    /// chain of transcript hashes. The session keeps no copy of the message.
    pub fn signing(&self, attempts: &[u8], message: &[u8]) -> Base {
        let digest = hash("sign", &[&self.digest, attempts, message]);
        Base {
            quorum: self.quorum.clone(),
            place: self.place,
            keys: self.keys.clone(),
            rid: self.rid,
            digest,
        }
    }

    /// The link of a signing session on its base.
    pub fn link(&self, line: Line) -> Link {
        Link {
            rid: self.rid,
            digest: self.digest,
            ..Link::new(line, self.quorum.clone(), self.place, self.keys.clone())
        }
    }
}

/// The parts of a pad besides the two places: the number of a pad under the run keys, or the modulus of one
/// under the pairwise keys.
enum Pad {
    Run([u8; 2]),
    Pair([u8; 8]),
}

/// The name of the tags of an echo or of the first round of OpenLong, which no other route has.
fn tag_name(route: Route) -> Option<Name> {
    match route {
        Route::Echo(name) => Some(name),
        Route::Spread(name) => Some(name),
        _ => None,
    }
}

/// Whether a field is the first round of OpenLong.
fn is_spread(route: Route) -> bool {
    match route {
        Route::Spread(_) => true,
        _ => false,
    }
}

/// Whether a field is an echo.
fn is_echo(route: Route) -> bool {
    match route {
        Route::Echo(_) => true,
        _ => false,
    }
}

/// Whether the reply lists this party's entry of a field of this route, which Test::OwnEntry tests.
fn is_listed(route: Route) -> bool {
    match route {
        Route::Listed => true,
        Route::Echo(_) => true,
        _ => false,
    }
}

/// The places of a range except this one, rising.
fn others(places: Range<usize>, place: usize) -> Vec<usize> {
    let mut others = Vec::with_capacity(places.end - places.start);
    let mut other = places.start;
    while other < places.end {
        if other != place {
            others.push(other);
        }
        other += 1;
    }
    others
}

/// The entries of a step's data, each moved into a `Secret` as it stands.
fn entries(mut data: Vec<Vec<u8>>) -> Vec<Entry> {
    let mut entries = Vec::with_capacity(data.len());
    let mut i = 0;
    while i < data.len() {
        entries.push(Secret::new(core::mem::replace(&mut data[i], Vec::new())));
        i += 1;
    }
    entries
}

/// The entries at these rising numbers, with their numbers. The others are wiped when the data is dropped.
fn take_listed(mut data: Vec<Entry>, listed: &[usize]) -> Vec<(usize, Entry)> {
    let mut taken = Vec::with_capacity(listed.len());
    let mut k = 0;
    while k < listed.len() {
        taken.push((listed[k], core::mem::take(&mut data[listed[k]])));
        k += 1;
    }
    taken
}

/// Ends the run under Test::Encoding unless what came has the expected lengths and ranges.
pub fn in_range(holds: bool) -> Result<(), End> {
    check(Test::Encoding, holds)
}

/// The tag of an echo from i to j on the bytes of its name, under a pairwise key and the transcript hash.
pub fn tag_of(key: &[u8], name: &[u8], i: &[u8], j: &[u8], digest: &Digest, x: &[u8]) -> [u8; TAG] {
    prf(key, "echo", &[name, i, j, digest, x]).bytes()
}

/// Whether two tags are equal, in a time that does not depend on where they differ.
pub fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let (mut differ, mut k) = (0u8, 0);
    while k < a.len() {
        differ |= a[k] ^ b[k];
        k += 1;
    }
    opened!(black_box(differ) == 0)
}
