//! The fields of a round: who sends each, what the coordinator does with it, and who reads it.
use crate::labels::Echo;
use crate::parties::{Parties, Side};
pub use moulin_core::pack::{Vector, fits, len, read_into, write_values};

/// What the coordinator does with a field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    /// It lists the senders' entries.
    Listed,
    /// It sums them.
    Summed,
    /// It lists the entries of an echo broadcast, and hands each tag to its receiver.
    Echo(Echo),
    /// The field has one entry for each receiver, and the coordinator hands each to its receiver.
    Handed,
    /// The engine's products. The coordinator sums them and decodes values, opens some to all and hands out the rest.
    Products,
}

/// One field of a round: its route, the form of one entry, its senders and its receivers.
#[derive(Clone, Debug)]
pub struct Field {
    /// How the coordinator treats the entries.
    pub route: Route,
    /// The form of a signer's entry.
    pub entry: Vec<Vector>,
    /// The form of a new party's entry.
    pub new_entry: Vec<Vector>,
    /// The senders.
    pub from: Side,
    /// The receivers.
    pub to: Side,
    /// For products: the number of opened values.
    pub opened: usize,
    /// The number of values handed to each signer.
    pub held: Vec<usize>,
    /// For products by carries: the base of the digits, which is 0 in all other fields.
    #[cfg(feature = "carries")]
    pub base: usize,
    /// The number of digits in an entry.
    #[cfg(feature = "carries")]
    pub digits: usize,
}

/// The bytes of a tag.
pub const TAG: usize = 32;

/// The form of the sum of one such vector from each sender. A sum over the integers has ceil(log2 senders) more bits.
pub fn summed(vector: Vector, senders: usize) -> Vector {
    let more = if vector.modulus == 0 { senders.next_power_of_two().ilog2() } else { 0 };
    Vector { count: vector.count, bits: vector.bits + more, modulus: vector.modulus }
}

/// Appends values of at most 128 bits in a form of any width.
pub fn write_long(form: Vector, out: &mut Vec<u8>, values: &[u128]) {
    if form.bits > 64 {
        form.write_wide(out, values);
    } else {
        let (mut words, mut over) = (Vec::with_capacity(values.len()), 0);
        for i in 0..values.len() {
            words.push(values[i] as u64);
            over |= values[i] >> 64;
        }
        assert!(over == 0, "a value is wider than its vector allows");
        form.write_words(out, &words);
    }
}

/// The values of a form of any width up to 128 bits.
pub fn read_long(form: Vector, bytes: &[u8]) -> Vec<u128> {
    if form.bits > 64 {
        return form.read_wide(bytes);
    }
    let words = form.read_words(bytes);
    let mut values = Vec::with_capacity(words.len());
    for i in 0..words.len() {
        values.push(words[i] as u128);
    }
    values
}

/// These vectors, this many times in a row.
fn repeated(vectors: &[Vector], times: usize) -> Vec<Vector> {
    let mut out = Vec::with_capacity(vectors.len() * times);
    for _ in 0..times {
        out.extend_from_slice(vectors);
    }
    out
}

impl Field {
    /// A field that S sends and S reads.
    pub fn new(route: Route, entry: &[Vector]) -> Self {
        let (from, to) = (Side::Signers, Side::Signers);
        Self {
            route,
            entry: entry.to_vec(),
            new_entry: entry.to_vec(),
            from,
            to,
            opened: 0,
            held: Vec::new(),
            #[cfg(feature = "carries")]
            base: 0,
            #[cfg(feature = "carries")]
            digits: 0,
        }
    }

    /// A field of values mod P that the coordinator sums.
    pub fn values(count: usize) -> Self {
        Self::new(Route::Summed, &[Vector::values(count)])
    }

    /// The field of the engine's products, with the number of opened values and of values handed to each signer.
    pub fn products(entry: Vector, opened: usize, held: Vec<usize>) -> Self {
        let mut field = Self::new(Route::Products, &[entry]);
        (field.opened, field.held) = (opened, held);
        field
    }

    /// The same field, sent by one group and read by another.
    pub fn between(mut self, from: Side, to: Side) -> Self {
        (self.from, self.to) = (from, to);
        self
    }

    /// The same list or echo with another form of entry for new parties. A handed field has one form, since its
    /// receivers split it by the form of their own entry.
    pub fn with_new_entry(mut self, entry: &[Vector]) -> Self {
        assert!(self.route != Route::Handed, "a handed field has one form of entry");
        self.new_entry = entry.to_vec();
        self
    }

    /// The form of the entry of the party at this place.
    pub fn entry_of(&self, parties: &Parties, place: usize) -> &[Vector] {
        if parties.is_new(place) { &self.new_entry } else { &self.entry }
    }

    /// Whether this place sends an entry.
    pub fn sends(&self, parties: &Parties, place: usize) -> bool {
        parties.holds(self.from, place)
    }

    /// Whether this place reads the field.
    pub fn gets(&self, parties: &Parties, place: usize) -> bool {
        parties.holds(self.to, place)
    }

    /// Whether the reply lists each sender's entry.
    pub fn lists(&self) -> bool {
        matches!(self.route, Route::Listed | Route::Echo(_))
    }

    /// The form of the field in the message of the party at this place, which is empty if it does not send it.
    pub fn sent_in(&self, parties: &Parties, place: usize) -> Vec<Vector> {
        if !self.sends(parties, place) {
            return Vec::new();
        }
        let (entry, receivers) = (self.entry_of(parties, place), parties.others(self.to, place));
        match self.route {
            Route::Echo(_) => {
                let mut form = entry.to_vec();
                form.push(Vector::bytes(TAG * receivers));
                form
            }
            Route::Handed => repeated(entry, receivers),
            _ => entry.to_vec(),
        }
    }

    /// The form of the field in the common part of the reply.
    pub fn common_in(&self, parties: &Parties) -> Vec<Vector> {
        let (senders, mut form) = (parties.places(self.from), Vec::new());
        match self.route {
            Route::Listed | Route::Echo(_) => {
                for place in senders.start..senders.end {
                    form.extend_from_slice(self.entry_of(parties, place));
                }
            }
            Route::Summed => {
                for i in 0..self.entry.len() {
                    form.push(summed(self.entry[i], parties.size(self.from)));
                }
            }
            Route::Handed => {}
            Route::Products => form.push(Vector::values(self.opened)),
        }
        form
    }

    /// Whether the party at this place reads the field's common part. A new party reads only the fields sent to it.
    pub fn read_by(&self, parties: &Parties, place: usize) -> bool {
        !parties.is_new(place) || self.to != Side::Signers
    }

    /// The form of the field in the private part of the reply to the party at this place.
    pub fn private_in(&self, parties: &Parties, place: usize) -> Vec<Vector> {
        if !self.gets(parties, place) {
            return Vec::new();
        }
        #[cfg(feature = "carries")]
        if self.base > 0 {
            return vec![crate::carries::form(self.held[place], self.base)];
        }
        let senders = parties.others(self.from, place);
        match self.route {
            Route::Listed | Route::Summed => Vec::new(),
            Route::Echo(_) => vec![Vector::bytes(TAG * senders)],
            Route::Handed => repeated(&self.entry, senders),
            Route::Products => vec![Vector::values(self.held[place])],
        }
    }
}

/// The form of the common part of the reply to this place. A new party's ends with the hash of what it does not read.
pub fn common_to(fields: &[Field], parties: &Parties, place: usize) -> Vec<Vector> {
    let mut form = Vec::new();
    for i in 0..fields.len() {
        if fields[i].read_by(parties, place) {
            form.extend_from_slice(&fields[i].common_in(parties));
        }
    }
    if parties.is_new(place) {
        form.push(Vector::bytes(64));
    }
    form
}

/// The form of the private part of the reply to this place.
pub fn private_to(fields: &[Field], parties: &Parties, place: usize) -> Vec<Vector> {
    let mut form = Vec::new();
    for i in 0..fields.len() {
        form.extend_from_slice(&fields[i].private_in(parties, place));
    }
    form
}

/// The form of the message of this place.
pub fn sent_by(fields: &[Field], parties: &Parties, place: usize) -> Vec<Vector> {
    let mut form = Vec::new();
    for i in 0..fields.len() {
        form.extend_from_slice(&fields[i].sent_in(parties, place));
    }
    form
}

/// The group that takes a round's reply: the new parties alone if every field goes to them, and else all.
pub fn readers(fields: &[Field]) -> Side {
    let mut new = !fields.is_empty();
    for i in 0..fields.len() {
        new &= fields[i].to == Side::New;
    }
    if new { Side::New } else { Side::All }
}

/// The group that sends a round's message: the senders of its fields, or S if it has no field.
pub fn senders(fields: &[Field]) -> Side {
    if fields.is_empty() {
        return Side::Signers;
    }
    let mut group = fields[0].from;
    for i in 1..fields.len() {
        if fields[i].from != group {
            group = Side::All;
        }
    }
    group
}
