//! One party's end of a session: session identifier, transcript hash, tags, session keys, streams and pads.
//!
//! All messages pass the coordinator. The transcript hash chains the common parts of its replies, and a tag under a
//! pair key covers that hash. So two honest parties that accept each other's tags have seen the same replies.
use core::hint::black_box;

use moulin_core::field::Scalar;
use moulin_core::hash::{Digest, Stream, draws_into, g, g_under, hash, prf};
use moulin_core::pack::{len, write_values};
use moulin_core::secret::Secret;

use crate::committee::{KEY, Task};
use crate::group::{Group, Kind, has, position, without};
use crate::suite::{ECHO, KEY_HASH, PAD, SESSION_KEY, SIGN, SOURCE, VIEW};
use crate::wire::{Field, Landed, Route, TAG};
use crate::{Abort, require};

/// The bytes of a commitment to a seed or a session key.
pub const COMMITMENT: usize = 192;

/// An entry of a message, which may hold secrets until it leaves.
pub type Entry = Secret<Vec<u8>>;

/// The fields of a round, with one entry for each.
pub type Message = (Vec<Field>, Vec<Entry>);

/// The entry that holds these values.
pub fn entry<F: Scalar>(values: &[F]) -> Entry {
    Secret::new(write_values(values))
}

/// An empty entry.
pub fn empty() -> Entry {
    Secret::new(Vec::new())
}

/// A message of one field.
pub fn single(field: Field, entry: Entry) -> Message {
    let (mut fields, mut entries) = (Vec::new(), Vec::new());
    fields.push(field);
    entries.push(entry);
    (fields, entries)
}

/// The stream of a party's own randomness, from a seed that serves once and the number of its purpose.
pub fn source(seed: &[u8; 64], purpose: u64) -> Stream {
    g(SOURCE, &[seed, &[], &purpose.to_le_bytes()])
}

/// A party's end of a session. The coordinator follows the public steps on a channel whose place lies past the group,
/// and replays a party on a channel with disclosed session keys. Neither holds pair keys, so neither forms or tests tags.
pub struct Channel {
    /// The parties.
    pub group: Group,
    /// The own place.
    pub me: usize,
    /// The session identifier.
    pub session: Digest,
    /// The transcript hash.
    pub view: Digest,
    /// The number of the round whose message comes next, from 1.
    pub round: usize,
    /// The pair keys by place.
    pub pair_keys: Secret<Vec<u8>>,
    /// Bytes that the next transcript hash covers after the common part. Only the sealed layer sets them.
    pub tail: Vec<u8>,
    session_keys: Secret<Vec<u8>>,
    fields: Vec<Field>,
    listed: Vec<Entry>,
}

fn lower_first(a: usize, b: usize) -> [usize; 2] {
    if a < b { [a, b] } else { [b, a] }
}

/// Whether two strings are equal, in a time that does not show where they differ.
pub fn same(a: &[u8], b: &[u8]) -> bool {
    let mut differ = (a.len() != b.len()) as u8;
    for k in 0..a.len().min(b.len()) {
        differ |= a[k] ^ b[k];
    }
    ct::open(black_box(differ) == 0)
}

/// The commitment to the session key of places a and b.
fn key_commitment(group: &Group, session: &Digest, a: usize, b: usize, key: &[u8]) -> [u8; COMMITMENT] {
    let [low, high] = lower_first(a, b);
    g_under(key, KEY_HASH, &[session, &group.number(low), &group.number(high)]).bytes()
}

/// The commitments to the session keys of one place, which are given by rising partner.
pub fn key_commitments(group: &Group, session: &Digest, place: usize, keys: &[u8]) -> Vec<u8> {
    let (partners, mut out) = (group.partners(place), Vec::new());
    for k in 0..partners.len() {
        let key = &keys[KEY * k..KEY * (k + 1)];
        out.extend_from_slice(&key_commitment(group, session, place, partners[k], key));
    }
    out
}

/// The next transcript hash.
pub fn chained(view: &Digest, common: &[u8], tail: &[u8]) -> Digest {
    if tail.is_empty() { hash(VIEW, &[view, common]) } else { hash(VIEW, &[view, common, tail]) }
}

impl Channel {
    /// The channel of the party at this place, before the first round.
    pub fn new(group: Group, me: usize, pair_keys: Secret<Vec<u8>>) -> Self {
        let (session_keys, fields, listed) = (Secret::new(Vec::new()), Vec::new(), Vec::new());
        Self {
            group,
            me,
            session: [0; 64],
            view: [0; 64],
            round: 1,
            pair_keys,
            tail: Vec::new(),
            session_keys,
            fields,
            listed,
        }
    }

    /// The channel on which the coordinator follows the common parts.
    pub fn follower(group: Group) -> Self {
        let me = group.size();
        Self::new(group, me, Secret::new(Vec::new()))
    }

    /// The channel on which the coordinator replays a party, on the session keys that it disclosed.
    pub fn replay(group: Group, me: usize, disclosed: &[u8]) -> Self {
        let (partners, mut keys) = (group.partners(me), Secret::new(vec![0; KEY * group.size()]));
        for k in 0..partners.len() {
            keys[KEY * partners[k]..KEY * (partners[k] + 1)]
                .copy_from_slice(&disclosed[KEY * k..KEY * (k + 1)]);
        }
        let mut channel = Self::new(group, me, Secret::new(Vec::new()));
        channel.session_keys = keys;
        channel
    }

    /// The parties, keys, identifier and transcript hash of a session that has ended well.
    pub fn rest(&self) -> Self {
        let mut rest = Self::new(self.group.clone(), self.me, Secret::new(self.pair_keys.to_vec()));
        (rest.session, rest.view) = (self.session, self.view);
        rest
    }

    /// A new chain of transcript hashes on the same parties and keys, for one online phase. A kind enters it if given.
    pub fn branch(&self, attempts: &[u8], message: &[u8], kind: &[u8]) -> Self {
        let mut branch = self.rest();
        branch.view = if kind.is_empty() {
            hash(SIGN, &[&self.view, attempts, message])
        } else {
            hash(SIGN, &[&self.view, attempts, message, kind])
        };
        branch
    }

    /// Whether this is a party's channel or its replay, and not the coordinator's.
    pub fn is_party(&self) -> bool {
        self.me < self.group.size()
    }

    /// Whether the own place is one of these.
    pub fn among(&self, places: &[usize]) -> bool {
        has(places, self.me)
    }

    /// The fields of the round that waits for its reply.
    pub fn fields(&self) -> &[Field] {
        &self.fields
    }

    fn pair_key(&self, other: usize) -> &[u8] {
        &self.pair_keys[KEY * other..KEY * (other + 1)]
    }

    /// The tag from place i to place j on x, or zeros on a channel with no pair keys.
    pub fn tag(&self, name: &[u8], i: usize, j: usize, x: &[u8]) -> [u8; TAG] {
        if self.pair_keys.is_empty() {
            return [0; TAG];
        }
        let (other, from, to) = (if i == self.me { j } else { i }, self.group.part(i), self.group.part(j));
        prf(self.pair_key(other), ECHO, &[name, &from, &to, &self.view, x]).bytes()
    }

    fn tags(&self, field: &Field, entry: &[u8], message: &mut Entry) {
        let (to, spread) = (&field.to[self.me], field.route == Route::Spread);
        let rows = if spread { field.spread(&self.group, entry) } else { Secret::new(Vec::new()) };
        let row = rows.len() / self.group.old.len();
        for r in 0..to.len() {
            let x = if spread { &rows[row * to[r]..row * (to[r] + 1)] } else { entry };
            message.extend_from_slice(&self.tag(&field.name, self.me, to[r], x));
        }
    }

    /// The message of a round, from one entry for each field. Entries of fields that the party does not send are dropped.
    pub fn send(&mut self, (fields, entries): Message) -> Vec<u8> {
        let mut message = Secret::new(Vec::new());
        for n in 0..fields.len() {
            if self.among(&fields[n].from) {
                assert!(entries[n].len() == len(&fields[n].sent(self.me)), "an entry has its field's form");
                message.extend_from_slice(&entries[n]);
                if fields[n].tags(self.me) > 0 {
                    self.tags(&fields[n], &entries[n], &mut message);
                }
            }
        }
        (self.fields, self.listed) = (fields, entries);
        message.to_vec()
    }

    /// Whether the tag that ends this piece from place i in field n is false.
    fn tag_fails(&self, landed: &Landed, n: usize, i: usize, piece: &[u8]) -> bool {
        let (field, (row, tag)) = (&landed.fields[n], piece.split_at(piece.len() - TAG));
        if field.route == Route::Echo {
            !same(&self.tag(&field.name, i, self.me, landed.entry(n, i)), tag)
        } else {
            !same(&self.tag(&field.name, i, self.me, row), tag)
        }
    }

    /// The first sender from place least on whose tag in field n is false, or the group's size.
    pub fn false_tag(&self, landed: &Landed, n: usize, least: usize) -> usize {
        let (sources, mut first) = (landed.fields[n].sources(self.me), self.group.size());
        for s in 0..sources.len() {
            let piece = landed.piece(n, s, landed.private.at(n).len() / sources.len());
            if sources[s] >= least && self.tag_fails(landed, n, sources[s], piece) {
                first = first.min(sources[s]);
            }
        }
        first
    }

    /// Tests a reply: its form, the own listed entries, and the tags.
    fn test(&mut self, incoming: &[u8]) -> Result<Landed, Abort> {
        let (fields, listed) = (core::mem::take(&mut self.fields), core::mem::take(&mut self.listed));
        require(!fields.is_empty(), Abort::OutOfTurn)?;
        let landed = match Landed::cut(fields, &self.group, self.me, incoming) {
            Some(landed) => landed,
            None => return Err(Abort::Malformed),
        };
        let (mut kept, mut blamed) = (true, self.group.size());
        for n in 0..if self.pair_keys_due() { landed.fields.len() } else { 0 } {
            let route = landed.fields[n].route;
            if (route == Route::List || route == Route::Echo) && self.among(&landed.fields[n].from) {
                kept = kept && same(landed.entry(n, self.me), &listed[n]);
            }
            if route == Route::Echo || route == Route::Spread {
                blamed = blamed.min(self.false_tag(&landed, n, 0));
            }
        }
        require(kept, Abort::OwnEntryChanged)?;
        if blamed == self.group.size() {
            Ok(landed)
        } else if self.group.kind == Kind::Plain || self.group.kind == Kind::Packed {
            Err(Abort::Complaint(self.group.number(blamed)[0]))
        } else {
            Err(Abort::FalseTag)
        }
    }

    /// Whether this is a live party's channel: it holds pair keys.
    fn pair_keys_due(&self) -> bool {
        !self.pair_keys.is_empty()
    }

    /// Takes the reply to the first round, whose first field lists the nonces.
    pub fn open(&mut self, task: &Task, incoming: &[u8]) -> Result<Landed, Abort> {
        let landed = self.test(incoming)?;
        self.session = task.session(landed.common.at(0));
        (self.view, self.round) = (chained(&self.session, landed.common.all(), &self.tail), 2);
        Ok(landed)
    }

    /// Takes the reply to a later round.
    pub fn take(&mut self, incoming: &[u8]) -> Result<Landed, Abort> {
        let landed = self.test(incoming)?;
        (self.view, self.round) = (chained(&self.view, landed.common.all(), &self.tail), self.round + 1);
        Ok(landed)
    }

    /// The session key with another place.
    fn session_key(&self, other: usize) -> Secret<[u8; KEY]> {
        let [low, high] = lower_first(self.me, other);
        let (low, high) = (self.group.part(low), self.group.part(high));
        Secret::new(prf(self.pair_key(other), SESSION_KEY, &[&self.session, &low, &high]).bytes())
    }

    /// Derives the session keys from the pair keys and the session identifier.
    pub fn derive_session_keys(&mut self) {
        if self.pair_keys.is_empty() {
            return;
        }
        let (partners, mut keys) =
            (self.group.partners(self.me), Secret::new(vec![0; KEY * self.group.size()]));
        for k in 0..partners.len() {
            let key = self.session_key(partners[k]);
            keys[KEY * partners[k]..KEY * (partners[k] + 1)].copy_from_slice(&key[..]);
        }
        self.session_keys = keys;
    }

    /// The session keys by rising partner, and none once they are erased.
    pub fn session_keys(&self) -> Secret<Vec<u8>> {
        let (partners, mut keys) = (self.group.partners(self.me), Secret::new(Vec::new()));
        for k in 0..if self.session_keys.is_empty() { 0 } else { partners.len() } {
            keys.extend_from_slice(&self.session_keys[KEY * partners[k]..KEY * (partners[k] + 1)]);
        }
        keys
    }

    /// Past the commit point the holders go on alone, at new places.
    pub fn narrow(&mut self) {
        let (holders, mut keys) = (&self.group.holders, Secret::new(Vec::new()));
        for h in 0..if self.pair_keys.is_empty() { 0 } else { holders.len() } {
            keys.extend_from_slice(self.pair_key(holders[h]));
        }
        (self.me, self.pair_keys) = (position(holders, self.me), keys);
        self.group = self.group.committed();
    }

    /// Waits for a reply to these fields, in which the party sent nothing.
    pub fn expect(&mut self, fields: Vec<Field>) {
        (self.fields, self.listed) = (fields, Vec::new());
    }

    /// Takes no further reply.
    pub fn close(&mut self) {
        (self.fields, self.listed) = (Vec::new(), Vec::new());
    }

    /// Erases the session keys.
    pub fn erase_session_keys(&mut self) {
        self.session_keys = Secret::new(Vec::new());
    }

    /// The stream under the session key of places i and j, one of which is the own place.
    fn stream(&self, label: &str, i: usize, j: usize, a: &[u8], b: &[u8]) -> Stream {
        let other = if i == self.me { j } else { i };
        let (key, i, j) =
            (&self.session_keys[KEY * other..KEY * (other + 1)], self.group.number(i), self.group.number(j));
        if b.is_empty() { g_under(key, label, &[&i, &j, a]) } else { g_under(key, label, &[&i, &j, a, b]) }
    }

    /// Adds count draws of the stream of each pair to the values from its start on, or subtracts them. The name tells
    /// the sharing that the stream serves.
    pub fn draw<F: Scalar>(
        &self,
        label: &str,
        name: &[u8],
        pairs: &[[usize; 2]],
        adds: bool,
        count: usize,
        into: &mut [F],
        starts: &[usize],
    ) {
        let mut first = 0;
        while first < pairs.len() {
            let (last, mut streams) = (pairs.len().min(first + 4), Vec::new());
            for k in first..last {
                streams.push(self.stream(label, pairs[k][0], pairs[k][1], name, &F::MODULUS.to_le_bytes()));
            }
            draws_into(streams, count, into, &starts[first..last], &[adds; 4][..last - first]);
            first = last;
        }
    }

    /// The stream of a pad between the own place and another: under the pair key if a context is given, and else under
    /// the session key.
    fn pad_stream<F: Scalar>(&self, label: &str, number: usize, context: &[u8], other: usize) -> Stream {
        let [low, high] = lower_first(self.me, other);
        if context.is_empty() {
            return self.stream(label, low, high, &(number as u16).to_le_bytes(), &[]);
        }
        let (low, high) = (self.group.part(low), self.group.part(high));
        prf(self.pair_key(other), label, &[context, &low, &high, &F::MODULUS.to_le_bytes()])
    }

    /// Adds a pad that cancels in the sum over these places: the lower place of each pair adds, and the higher subtracts.
    /// It reads the session keys if a label is given, and else the pair keys on the session identifier. Streams under
    /// session keys read no modulus, so a label with a number serves one field.
    pub fn pad<F: Scalar>(&self, label: &str, number: usize, over: &[usize], values: &mut [F]) {
        if label.is_empty() {
            self.padded(PAD, 0, &self.session, over, values);
        } else {
            self.padded(label, number, &[], over, values);
        }
    }

    /// The same under the pair keys, on a label and a context that serve once for each modulus.
    pub fn mask<F: Scalar>(&self, label: &str, context: &Digest, over: &[usize], values: &mut [F]) {
        self.padded(label, 0, context, over, values);
    }

    fn padded<F: Scalar>(
        &self,
        label: &str,
        number: usize,
        context: &[u8],
        over: &[usize],
        values: &mut [F],
    ) {
        let (others, mut first, count) = (without(over, self.me), 0, values.len());
        while first < others.len() {
            let (last, mut streams, mut adds) = (others.len().min(first + 4), Vec::new(), Vec::new());
            for k in first..last {
                streams.push(self.pad_stream::<F>(label, number, context, others[k]));
                adds.push(self.me < others[k]);
            }
            draws_into(streams, count, values, &[0; 4][..last - first], &adds);
            first = last;
        }
    }
}
