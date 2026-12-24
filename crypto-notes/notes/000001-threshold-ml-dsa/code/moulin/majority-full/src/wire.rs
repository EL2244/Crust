//! Byte encoding of vectors, and the routes by which the fields of a party's message in a round reach the
//! common and private parts of the coordinator's reply (section 2 of specs/moulin-majority.md).
use core::hint::black_box;
use core::ops::Range;
use std::sync::Arc;

use crate::field::{Fp, Fq, Scalar};
use crate::packed::routes::{Packing, at};
use crate::quorum::{Quorum, Side};
use crate::secret::Secret;
use crate::shamir::{groups, symbols};
use crate::task::Kind;

/// The form of a vector: `count` values of `bits` bits each, each below `modulus` unless `modulus` is 0.
///
/// The struct is packed so that it has no padding bytes, which would carry stack contents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C, packed(4))]
pub struct Vector {
    pub count: usize,
    pub bits: u32,
    pub modulus: u64,
}

impl Vector {
    /// `count` values modulo P.
    pub const fn values(count: usize) -> Self {
        Self { count, bits: Fp::BITS, modulus: Fp::MODULUS }
    }

    /// `count` values modulo q.
    pub const fn values_q(count: usize) -> Self {
        Self { count, bits: Fq::BITS, modulus: Fq::MODULUS }
    }

    /// `count` values of the field `F`.
    pub const fn of<F: Scalar>(count: usize) -> Self {
        Self { count, bits: F::BITS, modulus: F::MODULUS }
    }

    /// `count` integers of `bits` bits each, with no modulus.
    pub const fn integers(count: usize, bits: u32) -> Self {
        Self { count, bits, modulus: 0 }
    }

    pub const fn bytes(count: usize) -> Self {
        Self::integers(count, 8)
    }

    /// The length in bytes, rounded up to whole bytes.
    #[allow(clippy::len_without_is_empty)]
    pub const fn len(&self) -> usize {
        (self.count * self.bits as usize).div_ceil(8)
    }

    /// Appends values of at most 64 bits each, low bit first. Panics if a value is wider than the form allows
    /// or the count differs from the form.
    pub fn write_words(&self, out: &mut Vec<u8>, values: &[u64]) {
        let (mut writer, mut i) = (Writer::new(), 0);
        out.reserve(self.len());
        while i < values.len() {
            writer.push(out, values[i], self.bits);
            i += 1;
        }
        writer.end(out, values.len(), self);
    }

    /// Appends field values, which may be secret, in this form. Panics if a value is too wide or the count
    /// differs from the form.
    pub fn write_values<F: Scalar>(&self, out: &mut Vec<u8>, values: &[F]) {
        let (mut writer, mut i) = (Writer::new(), 0);
        out.reserve(self.len());
        while i < values.len() {
            writer.push(out, values[i].value(), self.bits);
            i += 1;
        }
        writer.end(out, values.len(), self);
    }

    /// Reads `count` values of up to 64 bits, zero past the end. Panics if one starts a byte or more past it.
    pub fn read_words(self, bytes: &[u8]) -> Vec<u64> {
        let (mut reader, mut values, mut i) = (Reader::new(), Vec::with_capacity(self.count), 0);
        while i < self.count {
            values.push(reader.take(bytes, self.bits));
            i += 1;
        }
        values
    }

    /// Whether bytes of this vector's length have each value in range and zero bits after the last value. The
    /// share in a stored share is secret, so the range test does not branch on any value.
    fn holds(self, bytes: &[u8]) -> bool {
        let used = self.count * self.bits as usize % 8;
        let free = self.modulus == 0 || self.modulus as u128 == 1 << self.bits;
        let closed = used == 0 || (!bytes.is_empty() && opened!(bytes[bytes.len() - 1] >> used == 0));
        closed && (free || opened!(black_box(self.over(bytes)) >> 63 == 0))
    }

    /// A word whose top bit is set if some value is at or above the modulus. Each modulus has fewer than 63
    /// bits, so such a value makes `modulus - 1 - value` negative.
    fn over(self, bytes: &[u8]) -> u64 {
        let (mut reader, top, mut over, mut i) = (Reader::new(), self.modulus - 1, 0, 0);
        while i < self.count {
            over |= top.wrapping_sub(reader.take(bytes, self.bits));
            i += 1;
        }
        over
    }
}

/// The state of a vector as it is written: the bits that wait for a whole word, and whether some value was
/// wider than its form.
struct Writer {
    pending: u128,
    held: u32,
    over: u128,
}

impl Writer {
    fn new() -> Self {
        Self { pending: 0, held: 0, over: 0 }
    }

    /// Adds a value of `bits` bits, at most 64, and appends each 64-bit word that it fills.
    fn push(&mut self, out: &mut Vec<u8>, value: u64, bits: u32) {
        self.over |= value as u128 >> bits;
        self.pending |= (value as u128) << self.held;
        self.held += bits;
        if self.held >= 64 {
            put(out, self.pending as u64, 8);
            self.pending >>= 64;
            self.held -= 64;
        }
    }

    /// Appends the last bytes once all values are added. Panics if a value was too wide or the number of
    /// values differs from the form.
    fn end(self, out: &mut Vec<u8>, count: usize, vector: &Vector) {
        put(out, self.pending as u64, self.held.div_ceil(8));
        // Values may be secret, so one test after the last value covers them all.
        assert!(opened!(black_box(self.over) == 0), "a value is wider than its vector allows");
        let bits = vector.bits as usize;
        assert!(
            count * bits == vector.count * bits,
            "a vector took more or fewer values than its form names"
        );
    }
}

/// The state of a vector as it is read: the bits read but not yet taken, and the next byte.
struct Reader {
    pending: u128,
    held: u32,
    at: usize,
    /// The bit at which the next value starts.
    start: usize,
}

impl Reader {
    fn new() -> Self {
        Self { pending: 0, held: 0, at: 0, start: 0 }
    }

    /// The next value of `bits` bits, at most 64, low bit first. Panics if the value starts a byte or more
    /// past the end of the bytes. Bits that lie past the end read as zero.
    fn take(&mut self, bytes: &[u8], bits: u32) -> u64 {
        assert!(self.start / 8 <= bytes.len(), "a vector is read past the end of its bytes");
        self.start += bits as usize;
        if self.held < bits {
            self.pending |= (word(bytes, self.at) as u128) << self.held;
            self.held += 64;
            self.at += 8;
        }
        let value = (self.pending & ((1u128 << bits) - 1)) as u64;
        self.pending >>= bits;
        self.held -= bits;
        value
    }
}

/// Appends the low `count` bytes of a word, low byte first.
#[inline]
fn put(out: &mut Vec<u8>, word: u64, count: u32) {
    let mut k = 0;
    while k < count {
        out.push((word >> (8 * k)) as u8);
        k += 1;
    }
}

/// The eight bytes from `at` on as a little-endian number, with zero for bytes past the end.
#[inline]
fn word(bytes: &[u8], at: usize) -> u64 {
    let (mut word, mut k) = (0, 0);
    while k < 8 {
        if at + k < bytes.len() {
            word |= (bytes[at + k] as u64) << (8 * k);
        }
        k += 1;
    }
    word
}

/// The bytes of a vector of field values.
pub fn write_values<F: Scalar>(values: &[F]) -> Vec<u8> {
    let mut out = Vec::new();
    Vector::of::<F>(values.len()).write_values(&mut out, values);
    out
}

/// All values of a vector of field values, with the count taken from the length. No two counts of 23-bit or
/// of 44-bit values take the same number of bytes, so the length fixes the count.
pub fn read_values<F: Scalar>(bytes: &[u8]) -> Vec<F> {
    let mut values = Vec::new();
    read_into(bytes, &mut values);
    values
}

/// Appends all values of a vector of field values, which may be secret, to a list that the caller wipes.
pub fn read_into<F: Scalar>(bytes: &[u8], values: &mut Vec<F>) {
    let count = 8 * bytes.len() / F::BITS as usize;
    let (mut reader, mut i) = (Reader::new(), 0);
    values.reserve(count);
    while i < count {
        values.push(F::reduce(reader.take(bytes, F::BITS)));
        i += 1;
    }
}

/// The total length in bytes of vectors written in a row.
pub fn len(vectors: &[Vector]) -> usize {
    let (mut len, mut i) = (0, 0);
    while i < vectors.len() {
        len += vectors[i].len();
        i += 1;
    }
    len
}

/// Whether bytes have the total length of these vectors in a row, with each value in range.
pub fn fits(vectors: &[Vector], bytes: &[u8]) -> bool {
    let (mut fits, mut at, mut i) = (bytes.len() == len(vectors), 0, 0);
    while fits && i < vectors.len() {
        let end = at + vectors[i].len();
        fits = vectors[i].holds(&bytes[at..end]);
        at = end;
        i += 1;
    }
    fits
}

/// The label of an echo or of the first round of OpenLong, which each of its tags takes in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Name {
    /// The echo dealt.
    Dealt,
    /// The echo that ends the check.
    Gate,
    /// The echo committed.
    Committed,
    /// The opening of the late seed sd in key generation.
    Omega,
    /// The first round of the opening of t tilde.
    Tz,
    /// Its second round.
    T,
    /// The echo stored.
    Stored,
    /// The first round of the key's entry into a batch.
    Load,
    /// Its second round.
    Loaded,
    /// The coin of a resharing.
    Coin,
    /// The combinations of a resharing.
    Rows,
    /// Round 1 of a signing session.
    Signing,
    /// The first round of the opening of w hat.
    W,
    /// Its second round.
    WListed,
    /// The opening of the statistic v.
    Gv,
    /// The opening of the accept bit b.
    Acc,
    /// The echo held of a packed batch.
    Held,
}

impl Name {
    /// The bytes of the label that the tags take in. They are fixed by the byte format and need not match the
    /// variant's name.
    pub fn bytes(self) -> Vec<u8> {
        match self {
            Self::Dealt => b"dealt".to_vec(),
            Self::Gate => b"gate".to_vec(),
            Self::Committed => b"locked".to_vec(),
            Self::Omega => b"omega".to_vec(),
            Self::Tz => b"Tz".to_vec(),
            Self::T => b"T".to_vec(),
            Self::Stored => b"stored".to_vec(),
            Self::Load => b"load".to_vec(),
            Self::Loaded => b"loaded".to_vec(),
            Self::Coin => b"coin".to_vec(),
            Self::Rows => b"rows".to_vec(),
            Self::Signing => b"sign".to_vec(),
            Self::W => b"w".to_vec(),
            Self::WListed => b"w listed".to_vec(),
            Self::Gv => b"gv".to_vec(),
            Self::Acc => b"acc".to_vec(),
            Self::Held => b"held".to_vec(),
        }
    }
}

/// What the coordinator does with a field.
#[derive(Clone, Copy, Debug)]
pub enum Route {
    /// It lists the parties' entries.
    Listed,
    /// It sums them modulo their modulus.
    Summed,
    /// It lists each entry of the echo with this label, and hands each tag to its receiver.
    Echo(Name),
    /// The field has one entry for each receiver, and the coordinator hands each to its receiver.
    Direct,
    /// The field has one entry for each party to which the sender deals, and the coordinator hands each to
    /// its receiver.
    Dealt,
    /// The coordinator keeps each entry, and no reply holds it.
    Told,
    /// The coordinator keeps the sum of the entries, and no reply holds it.
    Kept,
    /// The coordinator itself puts the entry into the common part.
    Added,
    /// The first round of OpenLong: the field has one vector, and a tag with this label for each other
    /// receiver on the shares that the vector gives it. The coordinator keeps all vectors, and hands each
    /// other receiver its shares and its tag.
    Spread(Name),
    /// The deal of a packed batch: each dealer sends the coordinator its corrections and offsets, and the
    /// coordinator hands each party its sums.
    Pack,
    /// A PackedReveal of a packed batch: each party sends its revealed values less its full-degree masks, and
    /// the coordinator returns each party its shares, with values in clear in the common part.
    Give,
}

/// One field of a round: its route, the form of one entry, who sends it and who receives it.
#[derive(Clone, Debug)]
pub struct Field {
    /// The route, split into parts that are always set. A `Route` would carry stack bytes in the places that
    /// it leaves unused, and lists of fields are freed as they stand. A route with no label keeps the first
    /// label, which is never read.
    kind: u32,
    name: Name,
    _fill: u8,
    pub entry: Vec<Vector>,
    /// The entry of a party that is not a dealer, or in an echo of a packed batch, not a signer. An `Option`
    /// here would carry stack bytes in its empty places.
    pub other_entry: Vec<Vector>,
    /// The parties that send the field, and those that read it, receive it or test its echo's tags.
    pub from: Side,
    pub to: Side,
    /// The per-party forms of a field with route `Pack` or `Give`. Other routes leave it empty.
    pub packing: Arc<Packing>,
    /// Bytes that follow an echo's label in the input of its tags. The echo that opens v in the online phase
    /// lists each live attempt's challenge here, so that parties that hold different picks fail Test::EchoTag
    /// before any share of z leaves. Other fields leave it empty.
    pub named: Vec<u8>,
}

/// The bytes of a tag.
pub const TAG: usize = 32;

/// The vectors of an entry, repeated `times` times in a row.
fn repeated(entry: &[Vector], times: usize) -> Vec<Vector> {
    let (mut form, mut i) = (Vec::with_capacity(entry.len() * times), 0);
    while i < times {
        form.extend_from_slice(entry);
        i += 1;
    }
    form
}

impl Field {
    /// A field with this route and entry, which S sends and S reads, except that the coordinator sends an
    /// `Added` field and alone reads a `Told` or `Kept` one.
    pub fn of(route: Route, entry: Vec<Vector>) -> Self {
        let (kind, name) = match route {
            Route::Listed => (0, Name::Dealt),
            Route::Summed => (1, Name::Dealt),
            Route::Echo(name) => (2, name),
            Route::Direct => (3, Name::Dealt),
            Route::Dealt => (4, Name::Dealt),
            Route::Told => (5, Name::Dealt),
            Route::Kept => (6, Name::Dealt),
            Route::Added => (7, Name::Dealt),
            Route::Spread(name) => (8, name),
            Route::Pack => (9, Name::Dealt),
            Route::Give => (10, Name::Dealt),
        };
        let from = if let Route::Added = route { Side::Coordinator } else { Side::Old };
        let to = if let Route::Told | Route::Kept = route { Side::Coordinator } else { Side::Old };
        let packing = Arc::new(Packing::default());
        Self { kind, name, _fill: 0, other_entry: entry.clone(), entry, from, to, packing, named: Vec::new() }
    }

    /// A field with route `Pack` and these per-party forms, which S sends and S reads.
    pub fn pack(packing: Packing) -> Self {
        Self { packing: Arc::new(packing), ..Self::of(Route::Pack, Vec::new()) }
    }

    /// A field with route `Give` and these per-party forms, which S sends and S reads.
    pub fn give(packing: Packing) -> Self {
        Self { packing: Arc::new(packing), ..Self::of(Route::Give, Vec::new()) }
    }

    /// The same as `of`, for an entry given as an array.
    pub fn new<const N: usize>(route: Route, entry: [Vector; N]) -> Self {
        let (mut list, mut i) = (Vec::with_capacity(N), 0);
        while i < N {
            list.push(entry[i]);
            i += 1;
        }
        Self::of(route, list)
    }

    pub fn route(&self) -> Route {
        match self.kind {
            0 => Route::Listed,
            1 => Route::Summed,
            2 => Route::Echo(self.name),
            3 => Route::Direct,
            4 => Route::Dealt,
            5 => Route::Told,
            6 => Route::Kept,
            7 => Route::Added,
            8 => Route::Spread(self.name),
            9 => Route::Pack,
            _ => Route::Give,
        }
    }

    /// A field of values modulo P that the coordinator sums.
    pub fn values(count: usize) -> Self {
        Self::new(Route::Summed, [Vector::values(count)])
    }

    /// A field of values that the dealers Reveal, summed by the coordinator.
    pub fn revealed(count: usize) -> Self {
        Self::values(count).from(Side::Dealers)
    }

    /// The same field, sent by another group of parties.
    pub fn from(mut self, from: Side) -> Self {
        self.from = from;
        self
    }

    /// The same field, sent by one group of parties and received by another.
    pub fn between(mut self, from: Side, to: Side) -> Self {
        self.from = from;
        self.to = to;
        self
    }

    /// The same echo, whose tags take in these bytes after its label.
    pub fn named_after(mut self, more: Vec<u8>) -> Self {
        assert!(matches!(self.route(), Route::Echo(_)), "only an Echo's tags read more bytes after its name");
        self.named = more;
        self
    }

    pub fn with_other_entry(mut self, entry: Vec<Vector>) -> Self {
        let listed = matches!(self.route(), Route::Listed | Route::Echo(_) | Route::Told);
        assert!(listed, "other fields have one form for all senders");
        self.other_entry = entry;
        self
    }

    /// The form of the entry of the party at this place. In an echo of a packed batch the signers add the
    /// main entry, and elsewhere the dealers do.
    pub fn entry_of(&self, quorum: &Quorum, place: usize) -> &[Vector] {
        let keeps = matches!(quorum.kind, Kind::Packed) && matches!(self.route(), Route::Echo(_));
        let adds = if keeps { quorum.is_signer(place) } else { quorum.is_dealer(place) };
        if adds { &self.entry } else { &self.other_entry }
    }

    pub fn sends(&self, quorum: &Quorum, place: usize) -> bool {
        quorum.has(self.from, place)
    }

    /// The places that receive the field's tags and handed entries. A dealt field goes to all its receivers,
    /// and any other field to its receivers but not to helpers.
    pub fn takers(&self, quorum: &Quorum) -> Range<usize> {
        if let Route::Dealt = self.route() { quorum.places(self.to) } else { quorum.targeted(self.to) }
    }

    /// Whether the party at this place receives the field's tags or handed entries.
    pub fn takes(&self, quorum: &Quorum, place: usize) -> bool {
        let takers = self.takers(quorum);
        takers.start <= place && place < takers.end
    }

    /// The number of places other than this one that receive the field's tags or handed entries.
    fn other_takers(&self, quorum: &Quorum, place: usize) -> usize {
        let takers = self.takers(quorum);
        takers.end - takers.start - self.takes(quorum, place) as usize
    }

    /// Whether the sender at place `i` deals to place `j` in this field.
    pub fn deals(&self, quorum: &Quorum, i: usize, j: usize) -> bool {
        quorum.deals(self.to, i, j)
    }

    /// The number of receivers' places to which the sender at this place deals.
    fn dealt_to(&self, quorum: &Quorum, place: usize) -> usize {
        let (places, mut count) = (quorum.places(self.to), 0);
        let mut other = places.start;
        while other < places.end {
            if self.deals(quorum, place, other) {
                count += 1;
            }
            other += 1;
        }
        count
    }

    /// The number of senders' places that deal to the party at this place.
    fn dealt_from(&self, quorum: &Quorum, place: usize) -> usize {
        let (places, mut count) = (quorum.places(self.from), 0);
        let mut other = places.start;
        while other < places.end {
            if self.deals(quorum, other, place) {
                count += 1;
            }
            other += 1;
        }
        count
    }

    /// The form of the shares that the first round of OpenLong hands one party: one value for each group of
    /// the vector.
    pub fn symbols(&self, quorum: &Quorum) -> Vector {
        let vector = self.entry[0];
        Vector { count: groups(vector.count, quorum.f), bits: vector.bits, modulus: vector.modulus }
    }

    /// The shares that a vector of the first round of OpenLong gives each party of S in turn, in the field
    /// that the form's modulus names.
    pub fn spread(&self, quorum: &Quorum, vector: &[u8]) -> Secret<Vec<u8>> {
        let form = self.symbols(quorum);
        if form.modulus == Fp::MODULUS {
            rows::<Fp>(quorum, form, vector)
        } else {
            rows::<Fq>(quorum, form, vector)
        }
    }

    /// The bytes of the tags that end the field in a sender's message.
    pub fn tags_in(&self, quorum: &Quorum, place: usize) -> usize {
        let tagged = matches!(self.route(), Route::Echo(_) | Route::Spread(_)) && self.sends(quorum, place);
        if tagged { TAG * self.other_takers(quorum, place) } else { 0 }
    }

    /// The form of the field in the message of the party at this place, empty if it does not send the field.
    pub fn sent_in(&self, quorum: &Quorum, place: usize) -> Vec<Vector> {
        if !self.sends(quorum, place) {
            return Vec::new();
        }
        let entry = self.entry_of(quorum, place);
        match self.route() {
            Route::Echo(_) | Route::Spread(_) => {
                let mut form = Vec::with_capacity(entry.len() + 1);
                form.extend_from_slice(entry);
                form.push(Vector::bytes(self.tags_in(quorum, place)));
                form
            }
            Route::Direct => repeated(entry, self.other_takers(quorum, place)),
            Route::Dealt => repeated(entry, self.dealt_to(quorum, place)),
            Route::Pack | Route::Give => at(&self.packing.sent, place),
            _ => entry.to_vec(),
        }
    }

    /// The form of the field in the common part of the reply.
    pub fn common_in(&self, quorum: &Quorum) -> Vec<Vector> {
        match self.route() {
            Route::Listed | Route::Echo(_) => {
                let (senders, mut form) = (quorum.places(self.from), Vec::new());
                let mut place = senders.start;
                while place < senders.end {
                    form.extend_from_slice(self.entry_of(quorum, place));
                    place += 1;
                }
                form
            }
            Route::Summed | Route::Added => self.entry.clone(),
            Route::Give => self.packing.common.clone(),
            _ => Vec::new(),
        }
    }

    /// The form of the field in the private part of the reply to the party at this place.
    pub fn private_in(&self, quorum: &Quorum, place: usize) -> Vec<Vector> {
        // Helpers too receive their sums and returned shares.
        if let Route::Pack | Route::Give = self.route() {
            return at(&self.packing.private, place);
        }
        if !self.takes(quorum, place) {
            return Vec::new();
        }
        let senders = quorum.others(self.from, place);
        match self.route() {
            Route::Echo(_) => repeated(&[Vector::bytes(TAG)], senders),
            Route::Spread(_) => repeated(&[self.symbols(quorum), Vector::bytes(TAG)], senders),
            Route::Direct => repeated(&self.entry, senders),
            Route::Dealt => repeated(&self.entry, self.dealt_from(quorum, place)),
            _ => Vec::new(),
        }
    }
}

/// The shares that a vector of the first round of OpenLong gives each party of S, each row written in the
/// form of one party's shares. The form's count is above 0, as in every such round.
fn rows<F: Scalar>(quorum: &Quorum, form: Vector, vector: &[u8]) -> Secret<Vec<u8>> {
    let mut values = Secret::new(Vec::new());
    read_into(vector, &mut values);
    let rows = symbols::<F>(&values, &quorum.old, quorum.f);
    assert!(form.count != 0, "chunk size must be non-zero");
    let (mut out, mut at) = (Secret::new(Vec::with_capacity(quorum.old.len() * form.len())), 0);
    while at < rows.len() {
        let end = if rows.len() - at < form.count { rows.len() } else { at + form.count };
        form.write_values(&mut out, &rows[at..end]);
        at = end;
    }
    out
}

/// The form of the common part of a reply.
pub fn common_form(fields: &[Field], quorum: &Quorum) -> Vec<Vector> {
    let (mut form, mut i) = (Vec::new(), 0);
    while i < fields.len() {
        form.extend_from_slice(&fields[i].common_in(quorum));
        i += 1;
    }
    form
}

/// The group of parties that receive a round's reply: the new parties alone or the signers alone if every
/// field goes to them, and else all parties.
pub fn readers(fields: &[Field]) -> Side {
    let (mut new, mut signers, mut i) = (!fields.is_empty(), !fields.is_empty(), 0);
    while i < fields.len() {
        new = new && matches!(fields[i].to, Side::New);
        signers = signers && matches!(fields[i].to, Side::Signers);
        i += 1;
    }
    if new {
        Side::New
    } else if signers {
        Side::Signers
    } else {
        Side::All
    }
}

/// The group of parties that send a round's message: those that send one of its fields, or S if it has none.
pub fn senders(fields: &[Field]) -> Side {
    let (mut group, mut first, mut i) = (Side::Old, true, 0);
    while i < fields.len() {
        let side = fields[i].from;
        if !matches!(side, Side::Coordinator) {
            group = if first { side } else { wider(group, side) };
            first = false;
        }
        i += 1;
    }
    group
}

/// The smallest group that holds two groups of senders. Rounding parties, dealers, signers and S each form a
/// prefix of the next, so the later one holds both, and the new parties or all parties hold both only as all
/// parties.
fn wider(group: Side, side: Side) -> Side {
    match (group, side) {
        (Side::New, Side::New) => Side::New,
        (Side::All, _) | (_, Side::All) | (Side::New, _) | (_, Side::New) => Side::All,
        (Side::Old, _) | (_, Side::Old) => Side::Old,
        (Side::Signers, _) | (_, Side::Signers) => Side::Signers,
        (Side::Dealers, _) | (_, Side::Dealers) => Side::Dealers,
        (Side::Rounders, _) | (_, Side::Rounders) => Side::Rounders,
        (Side::Coordinator, Side::Coordinator) => Side::Coordinator,
    }
}
