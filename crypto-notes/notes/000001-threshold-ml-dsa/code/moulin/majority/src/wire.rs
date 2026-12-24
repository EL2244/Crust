//! The fields of a round: who sends what, what the coordinator does with it, and where it stands in the reply.
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::pack::{Vector, fits, len, read_into, read_values};
use moulin_core::secret::Secret;
use moulin_core::shamir::{groups, symbols};

use crate::group::{Group, has, position, without};

/// The bytes of a tag.
pub const TAG: usize = 32;

/// Vectors in a row.
pub type Form = Vec<Vector>;

/// What the coordinator does with a field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    /// It lists the entries in the common part of the reply.
    List,
    /// It lists the entries, and hands on one tag from each sender to each receiver.
    Echo,
    /// It puts the sum of the entries into the common part.
    Sum,
    /// Each sender gives one piece for each of its receivers, and the coordinator hands them on.
    Hand,
    /// It keeps each vector, and hands each receiver a code symbol of it with the sender's tag.
    Spread,
    /// It keeps the entries.
    Tell,
    /// It writes the entry itself, into the common part.
    Word,
    /// It keeps the entries, and gives each party a piece that it computes from them.
    Give,
}

/// One field of a round.
#[derive(Clone)]
pub struct Field {
    /// What the coordinator does with it.
    pub route: Route,
    /// The name under which an echo or a spread is tagged.
    pub name: Vec<u8>,
    /// The senders.
    pub from: Vec<usize>,
    /// The form of the entry of each place. A word has its form at place 0.
    pub entry: Vec<Form>,
    /// The receivers of each place's pieces or tags.
    pub to: Vec<Vec<usize>>,
    /// The form of what each place is given.
    pub given: Vec<Form>,
}

impl Field {
    /// A field with one form for all senders, whose pieces or tags go to these receivers.
    pub fn new(
        group: &Group,
        route: Route,
        name: &[u8],
        from: &[usize],
        to: &[usize],
        form: &[Vector],
    ) -> Self {
        let (mut entry, mut targets, mut given) = (Vec::new(), Vec::new(), Vec::new());
        for i in 0..group.size() {
            entry.push(form.to_vec());
            targets.push(without(to, i));
            given.push(Vec::new());
        }
        Self { route, name: name.to_vec(), from: from.to_vec(), entry, to: targets, given }
    }

    /// A field with no tags and no pieces.
    pub fn plain(group: &Group, route: Route, from: &[usize], form: &[Vector]) -> Self {
        Self::new(group, route, &[], from, &[], form)
    }

    /// An echo from all of S to the holders.
    pub fn echo(group: &Group, name: &[u8], form: &[Vector]) -> Self {
        Self::new(group, Route::Echo, name, &group.olds(), &group.holders, form)
    }

    /// The same field, where these places add further vectors to their entries.
    pub fn and(mut self, places: &[usize], more: &[Vector]) -> Self {
        for i in 0..places.len() {
            self.entry[places[i]].extend_from_slice(more);
        }
        self
    }

    fn tagged(&self) -> bool {
        self.route == Route::Echo || self.route == Route::Spread
    }

    /// The form of the symbols that a spread gives one receiver.
    fn symbols(&self, group: &Group) -> Vector {
        let vector = self.entry[0][0];
        Vector { count: groups(vector.count, group.f), bits: vector.bits, modulus: vector.modulus }
    }

    /// The form of one piece from a sender to a receiver.
    fn piece(&self, group: &Group) -> Form {
        match self.route {
            Route::Echo => [Vector::bytes(TAG)].to_vec(),
            Route::Spread => [self.symbols(group), Vector::bytes(TAG)].to_vec(),
            Route::Hand => self.entry[0].clone(),
            _ => Vec::new(),
        }
    }

    /// The senders that give place j a piece.
    pub fn sources(&self, j: usize) -> Vec<usize> {
        let mut out = Vec::new();
        for i in 0..self.from.len() {
            if has(&self.to[self.from[i]], j) {
                out.push(self.from[i]);
            }
        }
        out
    }

    /// The form of the field in the message of place i, without tags.
    pub fn sent(&self, i: usize) -> Form {
        let mut form = Vec::new();
        let times = if self.route == Route::Hand { self.to[i].len() } else { 1 };
        for _ in 0..if has(&self.from, i) { times } else { 0 } {
            form.extend_from_slice(&self.entry[i]);
        }
        form
    }

    /// The bytes of tags that follow it.
    pub fn tags(&self, i: usize) -> usize {
        if self.tagged() && has(&self.from, i) { TAG * self.to[i].len() } else { 0 }
    }

    /// The form of the field in the common part.
    fn common(&self) -> Form {
        let mut form = Vec::new();
        if self.route == Route::List || self.route == Route::Echo {
            for i in 0..self.from.len() {
                form.extend_from_slice(&self.entry[self.from[i]]);
            }
        } else if self.route == Route::Sum || self.route == Route::Word {
            form.extend_from_slice(&self.entry[0]);
        }
        form
    }

    /// The form of the field in the private part of place j.
    fn private(&self, group: &Group, j: usize) -> Form {
        let (mut form, piece) = (self.given[j].clone(), self.piece(group));
        for _ in 0..self.sources(j).len() {
            form.extend_from_slice(&piece);
        }
        form
    }

    /// The code symbols of a spread's vector, one row of bytes for each place of S.
    pub fn spread(&self, group: &Group, vector: &[u8]) -> Secret<Vec<u8>> {
        let form = self.symbols(group);
        if form.modulus == Fp::MODULUS {
            rows::<Fp>(group, form, vector)
        } else {
            rows::<Fq>(group, form, vector)
        }
    }
}

fn rows<F: Scalar>(group: &Group, form: Vector, vector: &[u8]) -> Secret<Vec<u8>> {
    let mut values = Secret::new(Vec::new());
    read_into::<F>(vector, &mut values);
    let rows = symbols(&values, &group.old, group.f);
    let mut out = Secret::new(Vec::with_capacity(group.old.len() * form.len()));
    for j in 0..group.old.len() {
        form.write_values(&mut out, &rows[form.count * j..form.count * (j + 1)]);
    }
    out
}

/// Bytes cut into one piece for each field.
pub struct Cut {
    bytes: Secret<Vec<u8>>,
    starts: Vec<usize>,
}

impl Cut {
    /// The cut of bytes by forms, if the bytes have these lengths and each value lies in its range.
    fn of(forms: &[Form], bytes: &[u8]) -> Option<Self> {
        let (mut all, mut starts) = (Vec::new(), [0].to_vec());
        for i in 0..forms.len() {
            all.extend_from_slice(&forms[i]);
            starts.push(len(&all));
        }
        if fits(&all, bytes) { Some(Self { bytes: Secret::new(bytes.to_vec()), starts }) } else { None }
    }

    /// The message of place i, cut into each field's entry and tags: pieces 2n and 2n + 1 belong to field n.
    pub fn message(fields: &[Field], i: usize, bytes: &[u8]) -> Option<Self> {
        let mut forms = Vec::new();
        for n in 0..fields.len() {
            forms.push(fields[n].sent(i));
            forms.push([Vector::bytes(fields[n].tags(i))].to_vec());
        }
        Self::of(&forms, bytes)
    }

    /// All bytes.
    pub fn all(&self) -> &[u8] {
        &self.bytes
    }

    /// Piece number n.
    pub fn at(&self, n: usize) -> &[u8] {
        &self.bytes[self.starts[n]..self.starts[n + 1]]
    }
}

/// The coordinator's reply to a round: one part for all, and one for each place.
#[derive(Clone, Default)]
pub struct Reply {
    /// The part that all parties get, and that the transcript hash covers.
    pub common: Vec<u8>,
    /// The part of each place.
    pub private: Vec<Vec<u8>>,
}

/// The bytes that give the length of the common part.
const HEAD: usize = 4;

impl Reply {
    /// The bytes for a follower: the length of the common part, and that part.
    pub fn shared(&self) -> Vec<u8> {
        let mut bytes = (self.common.len() as u32).to_le_bytes().to_vec();
        bytes.extend_from_slice(&self.common);
        bytes
    }

    /// The bytes for place j: these, and then its own part.
    pub fn to(&self, j: usize) -> Vec<u8> {
        let mut bytes = self.shared();
        bytes.extend_from_slice(&self.private[j]);
        bytes
    }
}

/// Where the common part of a reply starts and ends. Each string has such a reading, and the forms are tested after it.
pub fn parts(incoming: &[u8]) -> [usize; 2] {
    let (head, mut length) = (incoming.len().min(HEAD), [0u8; HEAD]);
    length[..head].copy_from_slice(&incoming[..head]);
    [head, head + (u32::from_le_bytes(length) as usize).min(incoming.len() - head)]
}

/// A reply as one party reads it, once its form has passed.
pub struct Landed {
    /// The fields of the round.
    pub fields: Vec<Field>,
    /// The common part, by field.
    pub common: Cut,
    /// The private part, by field.
    pub private: Cut,
}

impl Landed {
    /// The reply to place j. A place past the group's end, which is the coordinator's, has no private part.
    pub fn cut(fields: Vec<Field>, group: &Group, j: usize, incoming: &[u8]) -> Option<Self> {
        let (mut all, mut own, [start, end]) = (Vec::new(), Vec::new(), parts(incoming));
        for n in 0..fields.len() {
            all.push(fields[n].common());
            own.push(if j < group.size() { fields[n].private(group, j) } else { Vec::new() });
        }
        let (common, private) = (Cut::of(&all, &incoming[start..end])?, Cut::of(&own, &incoming[end..])?);
        Some(Self { fields, common, private })
    }

    /// The listed entry of place i in field n.
    pub fn entry(&self, n: usize, i: usize) -> &[u8] {
        let (field, mut start) = (&self.fields[n], 0);
        for s in 0..position(&field.from, i) {
            start += len(&field.entry[field.from[s]]);
        }
        &self.common.at(n)[start..start + len(&field.entry[i])]
    }

    /// Vector v of the listed entries of these places in field n, one row for each place.
    pub fn rows<F: Scalar>(&self, n: usize, v: usize, places: &[usize]) -> Vec<F> {
        let mut rows = Vec::new();
        for i in 0..places.len() {
            let form = &self.fields[n].entry[places[i]];
            let start = len(&form[..v]);
            read_into(&self.entry(n, places[i])[start..start + form[v].len()], &mut rows);
        }
        rows
    }

    /// Vector v of the sum or word in field n.
    pub fn values<F: Scalar>(&self, n: usize, v: usize) -> Vec<F> {
        let form = &self.fields[n].entry[0];
        let start = len(&form[..v]);
        read_values(&self.common.at(n)[start..start + form[v].len()])
    }

    /// The piece that the s-th source gave in field n, whose pieces have this many bytes.
    pub fn piece(&self, n: usize, s: usize, bytes: usize) -> &[u8] {
        &self.private.at(n)[bytes * s..bytes * (s + 1)]
    }
}

/// Adds vector bytes of one form to sums.
fn add<F: Scalar>(sums: &mut [F], bytes: &[u8]) {
    let values = read_values::<F>(bytes);
    for k in 0..sums.len() {
        sums[k] = sums[k] + values[k];
    }
}

/// The sum over these places of the vector that starts at this byte of piece n.
pub fn sum<F: Scalar>(messages: &[Cut], from: &[usize], n: usize, start: usize, vector: Vector) -> Vec<F> {
    let mut sums = vec![F::ZERO; vector.count];
    for i in 0..from.len() {
        add(&mut sums, &messages[from[i]].at(n)[start..start + vector.len()]);
    }
    sums
}

fn write_sum(field: &Field, messages: &[Cut], n: usize, out: &mut Vec<u8>) {
    let mut start = 0;
    for v in 0..field.entry[0].len() {
        let vector = field.entry[0][v];
        if vector.modulus == Fp::MODULUS {
            vector.write_values(out, &sum::<Fp>(messages, &field.from, 2 * n, start, vector));
        } else {
            vector.write_values(out, &sum::<Fq>(messages, &field.from, 2 * n, start, vector));
        }
        start += vector.len();
    }
}

/// Hands each receiver of sender i its piece of field n.
fn hand(field: &Field, group: &Group, message: &Cut, n: usize, i: usize, private: &mut [Vec<u8>]) {
    let (to, entry, tags) = (&field.to[i], message.at(2 * n), message.at(2 * n + 1));
    let spread = field.route == Route::Spread;
    let rows = if spread { field.spread(group, entry) } else { Secret::new(Vec::new()) };
    let (row, piece) = (rows.len() / group.old.len(), len(&field.entry[0]));
    for r in 0..to.len() {
        let j = to[r];
        if field.route == Route::Hand {
            private[j].extend_from_slice(&entry[piece * r..piece * (r + 1)]);
        } else {
            private[j].extend_from_slice(&rows[row * j..row * (j + 1)]);
            private[j].extend_from_slice(&tags[TAG * r..TAG * (r + 1)]);
        }
    }
}

/// Lists the entry of sender i in field n, if the field lists its entries.
fn list(field: &Field, message: &Cut, n: usize, common: &mut Vec<u8>) {
    if field.route == Route::List || field.route == Route::Echo {
        common.extend_from_slice(message.at(2 * n));
    }
}

/// Lists and hands on what the senders of field n gave.
fn relay(
    field: &Field,
    group: &Group,
    messages: &[Cut],
    n: usize,
    common: &mut Vec<u8>,
    private: &mut [Vec<u8>],
) {
    let hands = field.tagged() || field.route == Route::Hand;
    for s in 0..field.from.len() {
        let i = field.from[s];
        list(field, &messages[i], n, common);
        if hands {
            hand(field, group, &messages[i], n, i, private);
        }
    }
}

/// The reply to the messages of all places. The coordinator's words stand in the order of their fields, and given
/// holds what it gives each place in a field of that route.
pub fn reply(
    fields: &[Field],
    group: &Group,
    messages: &[Cut],
    words: &[Vec<u8>],
    given: &[Vec<u8>],
) -> Reply {
    let (mut common, mut private, mut word) = (Vec::new(), vec![Vec::new(); group.size()], 0);
    for n in 0..fields.len() {
        let field = &fields[n];
        if field.route == Route::Sum {
            write_sum(field, messages, n, &mut common);
        } else if field.route == Route::Word {
            common.extend_from_slice(&words[word]);
            word += 1;
        } else if field.route == Route::Give {
            for j in 0..given.len() {
                private[j].extend_from_slice(&given[j]);
            }
        }
        relay(field, group, messages, n, &mut common, &mut private);
    }
    Reply { common, private }
}
