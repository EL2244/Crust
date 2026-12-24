//! One party's view of a session through an untrusted coordinator: the digest that honest parties keep alike, the
//! checks on each reply, echo broadcast by tags under pair keys, one-time encryption and zero-sharing.
use core::hint::black_box;

use crate::error::{Abort, check, due};
use crate::field::Scalar;
use crate::hash::{Digest, Stream, draws_into, hash, prf};
use crate::labels::{self, Echo};
use crate::parties::{Parties, Side};
use crate::secret::Secret;
use crate::task::{Kind, Task};
use crate::wire::{Field, Route, TAG, Vector, common_to, fits, len, private_to, read_into, senders, sent_by};

#[cfg(not(lean))]
mod wiped;
#[cfg(lean)]
pub use std::boxed::Box as Wiped;
#[cfg(not(lean))]
pub use wiped::Wiped;

/// The bytes of a pair key.
pub const PAIR_KEY: usize = 32;

/// One round: its fields, and this party's entry for each. An entry is empty where the party sends nothing.
pub struct Round {
    /// The fields.
    pub fields: Vec<Field>,
    /// The entries.
    pub data: Vec<Vec<u8>>,
}

impl Round {
    /// A round with one entry for each field.
    pub fn new(fields: Vec<Field>, data: Vec<Vec<u8>>) -> Self {
        Self { fields, data }
    }

    /// A round with these entries for its first fields, and none for the others.
    pub fn with_first(fields: Vec<Field>, mut data: Vec<Vec<u8>>) -> Self {
        while data.len() < fields.len() {
            data.push(Vec::new());
        }
        Self { fields, data }
    }

    /// A round in which this party has no entry.
    pub fn silent(fields: Vec<Field>) -> Self {
        Self::with_first(fields, Vec::new())
    }
}

/// A reply of the right form, read field by field.
pub struct Landed {
    fields: Vec<Field>,
    parties: Parties,
    common: Vec<u8>,
    private: Secret<Vec<u8>>,
    /// Where each field starts in the common and in the private part, with one more entry at the end of each.
    common_at: Vec<usize>,
    private_at: Vec<usize>,
    /// Whether the reader is a new party, whose common part ends with the hash of what it does not read.
    thin: bool,
}

impl Landed {
    /// A reply as the party at this place reads it. The caller has checked its lengths.
    pub fn at(
        fields: Vec<Field>,
        parties: Parties,
        place: usize,
        common: Vec<u8>,
        private: Secret<Vec<u8>>,
    ) -> Self {
        let (mut common_at, mut private_at) = (vec![0], vec![0]);
        for i in 0..fields.len() {
            let read =
                if fields[i].read_by(&parties, place) { len(&fields[i].common_in(&parties)) } else { 0 };
            common_at.push(common_at[i] + read);
            private_at.push(private_at[i] + len(&fields[i].private_in(&parties, place)));
        }
        let thin = parties.is_new(place);
        Self { fields, parties, common, private, common_at, private_at, thin }
    }

    /// What the coordinator follows of a round: the whole common part, and nothing private.
    pub fn whole(fields: Vec<Field>, parties: Parties, common: Vec<u8>) -> Self {
        let (mut common_at, mut private_at) = (vec![0], vec![0]);
        for i in 0..fields.len() {
            common_at.push(common_at[i] + len(&fields[i].common_in(&parties)));
            private_at.push(0);
        }
        Self { fields, parties, common, private: Secret::default(), common_at, private_at, thin: false }
    }

    /// The number of fields.
    pub fn count(&self) -> usize {
        self.fields.len()
    }

    /// The parties of the session.
    pub fn parties(&self) -> &Parties {
        &self.parties
    }

    /// The fields of the round.
    pub fn fields(&self) -> &[Field] {
        &self.fields
    }

    /// The whole common part.
    pub fn all_common(&self) -> &[u8] {
        &self.common
    }

    /// Field number i.
    pub fn field(&self, i: usize) -> &Field {
        &self.fields[i]
    }

    /// The common bytes of field i, which are empty if this party does not read it.
    pub fn common(&self, i: usize) -> &[u8] {
        &self.common[self.common_at[i]..self.common_at[i + 1]]
    }

    /// The private bytes of field i.
    pub fn private(&self, i: usize) -> &[u8] {
        &self.private[self.private_at[i]..self.private_at[i + 1]]
    }

    /// The number of senders of field i.
    pub fn senders(&self, i: usize) -> usize {
        self.parties.size(self.fields[i].from)
    }

    /// The vectors of the common bytes of field i.
    pub fn forms(&self, i: usize) -> Vec<Vector> {
        self.fields[i].common_in(&self.parties)
    }

    /// The listed entry of the sender at this place in field i.
    pub fn entry(&self, i: usize, place: usize) -> &[u8] {
        let (field, mut start) = (&self.fields[i], self.common_at[i]);
        for other in self.parties.places(field.from).start..place {
            start += len(field.entry_of(&self.parties, other));
        }
        &self.common[start..start + len(field.entry_of(&self.parties, place))]
    }

    /// The entry that the k-th other sender, in rising places, handed to this party in field i.
    pub fn handed(&self, i: usize, k: usize) -> &[u8] {
        let size = len(&self.fields[i].entry);
        &self.private(i)[size * k..size * (k + 1)]
    }

    /// The values of field i, whose common bytes are one vector of field elements.
    pub fn values<F: Scalar>(&self, i: usize) -> Vec<F> {
        let mut values = Vec::new();
        read_into(self.common(i), &mut values);
        values
    }

    /// The values that the senders of field i listed, sender by sender.
    pub fn listed<F: Scalar>(&self, i: usize) -> Vec<F> {
        let (mut values, from) = (Vec::new(), self.parties.places(self.fields[i].from));
        for place in from.start..from.end {
            read_into(self.entry(i, place), &mut values);
        }
        values
    }

    /// The common part as a new party gets it: the fields that it reads, and then the hash of the others.
    pub fn thinned(&self) -> Vec<u8> {
        let (mut read, mut rest) = (Vec::new(), Vec::new());
        for i in 0..self.fields.len() {
            if self.fields[i].to == Side::Signers {
                rest.extend_from_slice(self.common(i));
            } else {
                read.extend_from_slice(self.common(i));
            }
        }
        read.extend_from_slice(&hash(labels::REST, &[&rest]));
        read
    }

    /// The digest once it has taken in this reply. In a resharing all parties hash the common part in its thin form,
    /// so old and new parties hold one digest.
    fn digest(&self, before: &Digest) -> Digest {
        if self.parties.kind != Kind::Reshare {
            return hash(labels::VIEW, &[before, &self.common]);
        }
        let thin = if self.thin { self.common.to_vec() } else { self.thinned() };
        let cut = thin.len() - 64;
        hash(labels::VIEW, &[before, &thin[..cut], &thin[cut..]])
    }
}

/// One chain of digests at a party, or at the coordinator, which holds no key and makes no check.
pub struct Channel {
    /// The parties of the session.
    pub parties: Parties,
    /// This party's place among them.
    pub place: usize,
    /// False at the coordinator.
    pub is_party: bool,
    /// The session identifier, once round 0 has returned.
    pub sid: Digest,
    /// The digest of all replies so far.
    pub digest: Digest,
    /// The CRS seed of the stored share. Key generation has none.
    pub crs_seed: Option<Digest>,
    /// The pair keys by place, with unused bytes at this party's own place.
    keys: Secret<Vec<u8>>,
    /// The number of the next round to leave.
    next: u16,
    /// The task, until the first reply fixes sid.
    task: Option<Wiped<Task>>,
    /// The fields of the round that awaits its reply, in a box so that the empty place holds no old bytes of the stack.
    #[allow(clippy::box_collection)]
    waiting: Option<Box<Vec<Field>>>,
    /// This party's entries in the fields that are listed.
    own: Vec<Vec<u8>>,
}

impl Channel {
    /// The channel of a party before round 0.
    pub fn party(
        task: Task,
        new: usize,
        place: usize,
        keys: Secret<Vec<u8>>,
        crs_seed: Option<Digest>,
    ) -> Self {
        let (parties, sid, digest, task) =
            (Parties::of(&task, new), [0; 64], [0; 64], Some(Wiped::new(task)));
        let (waiting, own) = (None, Vec::new());
        Self { parties, place, is_party: true, sid, digest, crs_seed, keys, next: 0, task, waiting, own }
    }

    /// The coordinator's channel before round 0.
    pub fn coordinator(task: Task, new: usize, crs_seed: Option<Digest>) -> Self {
        let mut channel = Self::party(task, new, 0, Secret::new(Vec::new()), crs_seed);
        channel.is_party = false;
        channel
    }

    /// A channel among the same parties under the same keys, on this digest.
    fn on(&self, digest: Digest) -> Self {
        Self {
            parties: self.parties.clone(),
            place: self.place,
            is_party: self.is_party,
            sid: self.sid,
            digest,
            crs_seed: self.crs_seed,
            keys: Secret::new(self.keys.to_vec()),
            next: 1,
            task: None,
            waiting: None,
            own: Vec::new(),
        }
    }

    /// The channel of a ready batch, from which its requests branch.
    pub fn kept(&self) -> Self {
        self.on(self.digest)
    }

    /// The channel of a request, whose digest starts from the batch's, the attempts and the message.
    pub fn branch(&self, attempts: &[u8], message: &[u8]) -> Self {
        self.on(hash(labels::SIGN, &[&self.digest, attempts, message]))
    }

    /// The number of the round that is about to leave.
    pub fn round(&self) -> u16 {
        self.next
    }

    /// This party's index in its committee.
    pub fn index(&self) -> u8 {
        self.parties.index(self.place)
    }

    /// The pair key with the party at this place.
    pub fn key(&self, other: usize) -> &[u8] {
        &self.keys[PAIR_KEY * other..PAIR_KEY * (other + 1)]
    }

    /// Sets that key.
    pub fn set_key(&mut self, other: usize, key: &[u8]) {
        self.keys[PAIR_KEY * other..PAIR_KEY * (other + 1)].copy_from_slice(key);
    }

    /// This party's message for a round whose reply it then awaits, or None if it sends nothing in the round.
    pub fn send(&mut self, round: Round) -> Option<Vec<u8>> {
        let (sends, message) = (self.parties.holds(senders(&round.fields), self.place), self.message(&round));
        self.own = Vec::new();
        for i in 0..round.fields.len() {
            self.own.push(if round.fields[i].lists() { round.data[i].to_vec() } else { Vec::new() });
        }
        self.waiting = Some(Box::new(round.fields));
        self.next = self.next.wrapping_add(1);
        if sends { Some(message) } else { None }
    }

    /// The fields that this party sends, each echo followed by its tags.
    pub fn message(&self, round: &Round) -> Vec<u8> {
        assert!(round.fields.len() == round.data.len(), "a round has one entry for each field");
        let length = len(&sent_by(&round.fields, &self.parties, self.place));
        let mut message = Vec::with_capacity(length);
        for i in 0..round.fields.len() {
            self.append(&mut message, &round.fields[i], &round.data[i]);
        }
        assert!(message.len() == length, "a message has the length that its fields name");
        ct::open_slice(&message);
        message
    }

    fn append(&self, message: &mut Vec<u8>, field: &Field, entry: &[u8]) {
        if field.sends(&self.parties, self.place) {
            message.extend_from_slice(entry);
            if let Route::Echo(echo) = field.route {
                self.append_tags(message, echo, field.to, entry);
            }
        }
    }

    /// One tag on an entry for each other party of a group.
    fn append_tags(&self, message: &mut Vec<u8>, echo: Echo, to: Side, entry: &[u8]) {
        let receivers = self.parties.places(to);
        for other in receivers.start..receivers.end {
            if other != self.place {
                message.extend_from_slice(&self.tag(echo, other, self.place, other, entry));
            }
        }
    }

    /// Takes the reply to the round that waits, its common part and then this party's private part. It checks forms
    /// (C3), own entries (C2) and tags (C4) before anything reads the reply, and then moves the digest on.
    pub fn receive(&mut self, incoming: &[u8]) -> Result<Landed, Abort> {
        let (fields, place) = (*due(self.waiting.take())?, self.place);
        let (common, private) =
            (common_to(&fields, &self.parties, place), private_to(&fields, &self.parties, place));
        let cut = len(&common);
        check(Abort::Form, cut <= incoming.len())?;
        check(Abort::Form, fits(&common, &incoming[..cut]) && fits(&private, &incoming[cut..]))?;
        #[cfg(feature = "carries")]
        check(Abort::Form, crate::carries::handed_hold(&fields, &self.parties, place, &incoming[cut..]))?;
        let (common, private) = (incoming[..cut].to_vec(), Secret::new(incoming[cut..].to_vec()));
        let landed = Landed::at(fields, self.parties.clone(), place, common, private);
        let (mut listed, mut tagged) = (true, true);
        for i in 0..landed.count() {
            listed &= self.lists_own(&landed, i);
        }
        check(Abort::OwnEntry, listed)?;
        for i in 0..landed.count() {
            tagged &= self.echoed(&landed, i);
        }
        check(Abort::Echo, tagged)?;
        self.absorb(&landed);
        Ok(landed)
    }

    /// Whether field i holds this party's entry at its place, if the party sent one and reads the list.
    fn lists_own(&self, landed: &Landed, i: usize) -> bool {
        let field = landed.field(i);
        if field.lists() && field.sends(&self.parties, self.place) && field.read_by(&self.parties, self.place)
        {
            same(landed.entry(i, self.place), &self.own[i])
        } else {
            true
        }
    }

    /// Whether all tags of field i hold, if it is an echo to this party.
    fn echoed(&self, landed: &Landed, i: usize) -> bool {
        let gets = landed.field(i).gets(&self.parties, self.place);
        match landed.field(i).route {
            Route::Echo(echo) => !gets || self.tags_hold(landed, i, echo),
            _ => true,
        }
    }

    /// Whether each sender's tag holds on its entry and this party's digest.
    fn tags_hold(&self, landed: &Landed, i: usize, echo: Echo) -> bool {
        let (from, mut holds, mut k) = (self.parties.places(landed.field(i).from), true, 0);
        for sender in from.start..from.end {
            if sender != self.place {
                let due = self.tag(echo, sender, sender, self.place, landed.entry(i, sender));
                holds &= same(&due, &landed.private(i)[TAG * k..TAG * (k + 1)]);
                k += 1;
            }
        }
        holds
    }

    /// Moves the digest on by a reply. The first reply lists the nonces, and so fixes sid.
    pub fn absorb(&mut self, landed: &Landed) {
        if let Some(task) = self.task.take() {
            self.sid = task.sid(landed.common(0));
            self.digest = self.sid;
        }
        self.digest = landed.digest(&self.digest);
    }

    /// The tag of an echo from place i to place j, under the key with the other of the two.
    fn tag(&self, echo: Echo, other: usize, i: usize, j: usize, entry: &[u8]) -> [u8; TAG] {
        let (from, to) = (self.parties.number_bytes(i), self.parties.number_bytes(j));
        prf(self.key(other), labels::ECHO, &[&echo.name(), &from, &to, &self.digest, entry]).bytes()
    }

    /// The key stream of the session's one encryption to the party at this place, or from it.
    pub fn key_stream(&self, other: usize, to_other: bool) -> Stream {
        let (i, j) = if to_other { (self.place, other) } else { (other, self.place) };
        let (from, to) = (self.parties.number_bytes(i), self.parties.number_bytes(j));
        prf(self.key(other), labels::ENCRYPT, &[&self.sid, &from, &to])
    }

    /// The numbers of this party and another, the lower one first.
    pub fn pair_numbers(&self, other: usize) -> (Vec<u8>, Vec<u8>) {
        let (low, high) = if self.place < other { (self.place, other) } else { (other, self.place) };
        (self.parties.number_bytes(low), self.parties.number_bytes(high))
    }

    /// The stream that this signer and another share for a share of zero. The input has one part or two.
    pub fn zero_stream(&self, other: usize, label: &str, input: &[Vec<u8>]) -> Stream {
        let (low, high) = self.pair_numbers(other);
        if input.len() == 1 {
            prf(self.key(other), label, &[&low, &high, &input[0]])
        } else {
            prf(self.key(other), label, &[&low, &high, &input[0], &input[1]])
        }
    }

    /// Adds the streams shared with the signers at up to four places from first on.
    fn add_four<F: Scalar>(&self, first: usize, label: &str, input: &[Vec<u8>], values: &mut [F]) {
        let (mut streams, mut starts, mut adds) = (Vec::new(), Vec::new(), Vec::new());
        for other in first..first + 4 {
            if other < self.parties.signers.len() && other != self.place {
                streams.push(self.zero_stream(other, label, input));
                starts.push(0);
                adds.push(self.place < other);
            }
        }
        if !streams.is_empty() {
            draws_into(streams, values.len(), values, &starts, &adds);
        }
    }

    /// Adds this signer's share of zero: one stream for each other signer, added toward higher places and taken away
    /// toward lower ones. The shares cancel just if all signers took the same input. The coordinator adds nothing.
    pub fn add_zero<F: Scalar>(&self, label: &str, input: &[Vec<u8>], values: &mut [F]) {
        if self.is_party {
            for group in 0..(self.parties.signers.len() + 3) / 4 {
                self.add_four(4 * group, label, input, values);
            }
        }
    }
}

/// Whether two strings are equal, in a time that does not show where they differ.
pub fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut differ = 0;
    for i in 0..a.len() {
        differ |= a[i] ^ b[i];
    }
    ct::open(black_box(differ) == 0)
}

#[cfg(test)]
mod tests;
