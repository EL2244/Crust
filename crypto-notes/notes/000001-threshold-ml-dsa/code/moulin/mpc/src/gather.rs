//! The coordinator's work in one round: it lists, sums and hands on the parties' fields.
use crate::channel::Landed;
use crate::error::Abort;
use crate::field::Fp;
use crate::parties::Parties;
use crate::wire::{Field, Route, TAG, Vector, fits, len, senders, sent_by, summed, write_values};

/// The running sum of one vector: in words, or in double words if a sum can pass 63 bits.
struct Sum {
    narrow: Vec<u64>,
    wide: Vec<u128>,
}

impl Sum {
    fn new(vector: Vector, senders: usize) -> Self {
        if summed(vector, senders).bits < 64 {
            Self { narrow: vec![0; vector.count], wide: Vec::new() }
        } else {
            Self { narrow: Vec::new(), wide: vec![0; vector.count] }
        }
    }

    /// Adds one sender's vector, mod its modulus if it has one.
    fn add(&mut self, vector: Vector, bytes: &[u8]) {
        if vector.bits > 64 {
            let values = vector.read_wide(bytes);
            for i in 0..self.wide.len() {
                self.wide[i] += values[i];
            }
            return;
        }
        let values = vector.read_words(bytes);
        for i in 0..self.wide.len() {
            self.wide[i] += values[i] as u128;
        }
        for i in 0..self.narrow.len() {
            let sum = self.narrow[i] + values[i];
            self.narrow[i] = if sum >= vector.modulus { sum - vector.modulus } else { sum };
        }
    }

    fn write(&self, form: Vector, out: &mut Vec<u8>) {
        if form.bits < 64 {
            form.write_words(out, &self.narrow);
        } else if form.bits > 64 {
            form.write_wide(out, &self.wide);
        } else {
            let mut words = Vec::with_capacity(self.wide.len());
            for i in 0..self.wide.len() {
                words.push(self.wide[i] as u64);
            }
            form.write_words(out, &words);
        }
    }
}

/// One round at the coordinator.
pub struct Gather {
    fields: Vec<Field>,
    parties: Parties,
    /// For each field, the senders' bytes by place if it is listed or handed on, and else one sum for each vector.
    entries: Vec<Vec<Vec<u8>>>,
    sums: Vec<Vec<Sum>>,
    /// Whether each place has sent its message, or owes none.
    taken: Vec<bool>,
    /// The sums of a round with no products.
    none: Vec<u64>,
}

fn is_summed(field: &Field) -> bool {
    field.route == Route::Summed || field.route == Route::Products
}

impl Gather {
    /// An open round, with no message yet.
    pub fn new(fields: Vec<Field>, parties: Parties) -> Self {
        let (mut entries, mut sums, mut taken) = (Vec::new(), Vec::new(), Vec::new());
        for i in 0..fields.len() {
            let (mut listed, mut summed) = (Vec::new(), Vec::new());
            if is_summed(&fields[i]) {
                for k in 0..fields[i].entry.len() {
                    summed.push(Sum::new(fields[i].entry[k], parties.size(fields[i].from)));
                }
            } else {
                for _ in 0..parties.count() {
                    listed.push(Vec::new());
                }
            }
            #[cfg(feature = "carries")]
            if fields[i].base > 0 {
                summed = vec![Sum { narrow: vec![0; fields[i].digits + fields[i].opened], wide: Vec::new() }];
            }
            entries.push(listed);
            sums.push(summed);
        }
        for place in 0..parties.count() {
            taken.push(!parties.holds(senders(&fields), place));
        }
        Self { fields, parties, entries, sums, taken, none: Vec::new() }
    }

    /// The places that still owe a message.
    pub fn owing(&self) -> Vec<usize> {
        let mut owing = Vec::new();
        for place in 0..self.taken.len() {
            if !self.taken[place] {
                owing.push(place);
            }
        }
        owing
    }

    /// Takes a message, if this place owes one and it has the round's form.
    pub fn take(&mut self, place: usize, message: &[u8]) -> Result<(), Abort> {
        if place >= self.taken.len() || self.taken[place] {
            return Err(Abort::Message);
        }
        if !fits(&sent_by(&self.fields, &self.parties, place), message) {
            return Err(Abort::Message);
        }
        #[cfg(feature = "carries")]
        if !crate::carries::sent_hold(&self.fields, &self.parties, place, message) {
            return Err(Abort::Message);
        }
        self.taken[place] = true;
        let mut at = 0;
        for i in 0..self.fields.len() {
            let end = at + len(&self.fields[i].sent_in(&self.parties, place));
            if self.fields[i].sends(&self.parties, place) {
                self.add(i, place, &message[at..end]);
            }
            at = end;
        }
        Ok(())
    }

    fn add(&mut self, i: usize, place: usize, bytes: &[u8]) {
        if !is_summed(&self.fields[i]) {
            self.entries[i][place] = bytes.to_vec();
            return;
        }
        #[cfg(feature = "carries")]
        if self.fields[i].base > 0 {
            return self.add_carried(i, bytes);
        }
        let mut at = 0;
        for k in 0..self.sums[i].len() {
            let vector = self.fields[i].entry[k];
            self.sums[i][k].add(vector, &bytes[at..at + vector.len()]);
            at += vector.len();
        }
    }

    /// Adds one sender's digits, and its shares of opened slots after them, over the integers. 128 shares fit a word.
    #[cfg(feature = "carries")]
    fn add_carried(&mut self, i: usize, bytes: &[u8]) {
        let (field, sums) = (&self.fields[i], &mut self.sums[i][0].narrow);
        let (cut, shares) = (field.entry[0].len(), field.entry[1]);
        let digits = crate::carries::read(&bytes[..cut], field.digits, field.base);
        for k in 0..digits.len() {
            sums[k] += digits[k];
        }
        let values = shares.read_words(&bytes[cut..]);
        for k in 0..values.len() {
            sums[field.digits + k] += values[k];
        }
    }

    /// Writes the opened values, and each signer's carries as digits.
    #[cfg(feature = "carries")]
    fn write_carries(&self, i: usize, handed: &[Vec<Fp>], common: &mut Vec<u8>, private: &mut [Vec<u8>]) {
        common.extend_from_slice(&write_values(&handed[0]));
        for place in 1..handed.len() {
            let mut digits = Vec::with_capacity(handed[place].len());
            for k in 0..handed[place].len() {
                digits.push(crate::field::Scalar::value(handed[place][k]) as u8);
            }
            crate::carries::write(&mut private[place - 1], &digits, self.fields[i].base);
        }
    }

    /// The sums of the engine's products, if this round holds them, and else nothing.
    pub fn products(&self) -> &[u64] {
        let mut at = self.fields.len();
        for i in 0..self.fields.len() {
            if self.fields[i].route == Route::Products && at == self.fields.len() {
                at = i;
            }
        }
        if at < self.fields.len() { &self.sums[at][0].narrow } else { &self.none }
    }

    /// The common part of the reply and each place's private part. handed holds what the products decode to: the
    /// opened values, and then each signer's values.
    pub fn close(mut self, handed: Vec<Vec<Fp>>) -> (Landed, Vec<Vec<u8>>) {
        let (mut common, mut private) = (Vec::new(), Vec::new());
        for _ in 0..self.parties.count() {
            private.push(Vec::new());
        }
        for i in 0..self.fields.len() {
            #[cfg(feature = "carries")]
            if self.fields[i].base > 0 {
                self.write_carries(i, &handed, &mut common, &mut private);
                continue;
            }
            if self.fields[i].route == Route::Products {
                common.extend_from_slice(&write_values(&handed[0]));
                for place in 1..handed.len() {
                    private[place - 1].extend_from_slice(&write_values(&handed[place]));
                }
            } else if self.fields[i].route == Route::Summed {
                let forms = self.fields[i].common_in(&self.parties);
                for k in 0..forms.len() {
                    self.sums[i][k].write(forms[k], &mut common);
                }
            } else {
                self.hand_on(i, &mut common, &mut private);
            }
        }
        (Landed::whole(self.fields, self.parties, common), private)
    }

    /// Lists each sender's entry of field i, and hands its tags or its entries to their receivers.
    fn hand_on(&mut self, i: usize, common: &mut Vec<u8>, private: &mut [Vec<u8>]) {
        for sender in self.parties.places(self.fields[i].from) {
            let entry = core::mem::take(&mut self.entries[i][sender]);
            let length = len(self.fields[i].entry_of(&self.parties, sender));
            let listed = if self.fields[i].lists() { length } else { 0 };
            let each = match self.fields[i].route {
                Route::Echo(_) => TAG,
                Route::Handed => length,
                _ => 0,
            };
            common.extend_from_slice(&entry[..listed]);
            let mut at = listed;
            for receiver in self.parties.places(self.fields[i].to) {
                if receiver != sender {
                    private[receiver].extend_from_slice(&entry[at..at + each]);
                    at += each;
                }
            }
        }
    }
}
