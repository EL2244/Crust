//! Products by carries (specs/moulin-unaided-engine.md, section 4.4): digits below the number of signers on the wire, and
//! the steps of a session around them. Digits on the wire are public, so reading them may divide.
use crate::layout::{Layout, SLOTS};
use crate::parties::Parties;
use crate::wire::{Field, Vector, len, read_long, write_long};

/// The digits in one word, low digit first.
pub const PER_WORD: usize = 11;

/// The base to the power k, for a base up to 128 and k up to 11.
fn power(base: usize, k: usize) -> u128 {
    let mut x = 1;
    for _ in 0..k {
        x *= base as u128;
    }
    x
}

/// The words that hold this many digits, each of ceil(11 log2 base) bits.
pub fn form(count: usize, base: usize) -> Vector {
    Vector::integers((count + PER_WORD - 1) / PER_WORD, 128 - (power(base, PER_WORD) - 1).leading_zeros())
}

/// Appends digits below the base, which are public from here on.
pub fn write(out: &mut Vec<u8>, digits: &[u8], base: usize) {
    ct::open_slice(digits);
    let form = form(digits.len(), base);
    let mut words = vec![0u128; form.count];
    for k in 0..digits.len() {
        let i = digits.len() - 1 - k;
        assert!((digits[i] as usize) < base, "a digit lies below its base");
        words[i / PER_WORD] = words[i / PER_WORD] * base as u128 + digits[i] as u128;
    }
    write_long(form, out, &words);
}

/// Whether each word holds digits below the base, with zeros at the unused digits of the last. The caller has
/// tested the length.
pub(crate) fn holds(bytes: &[u8], count: usize, base: usize) -> bool {
    let (words, whole, mut holds) = (read_long(form(count, base), bytes), power(base, PER_WORD), true);
    for i in 0..words.len() {
        let left = count - PER_WORD * i;
        holds &= words[i] < if left < PER_WORD { power(base, left) } else { whole };
    }
    holds
}

/// The digits of bytes whose form has passed.
pub fn read(bytes: &[u8], count: usize, base: usize) -> Vec<u64> {
    // A word splits at six digits into two halves of at most 42 bits.
    let (words, half) = (read_long(form(count, base), bytes), power(base, 6));
    let (base, mut digits) = (base as u64, Vec::with_capacity(count));
    for i in 0..words.len() {
        let mut rest = (words[i] % half) as u64;
        for k in 0..PER_WORD {
            if k == 6 {
                rest = (words[i] / half) as u64;
            }
            if digits.len() < count {
                digits.push(rest % base);
            }
            rest /= base;
        }
    }
    digits
}

/// Whether pair p has a slot that is not opened.
pub(crate) fn hides(layout: &Layout, p: usize) -> bool {
    let (opened, mut count) = (layout.opened_in(p), 0);
    for r in 0..opened.len() {
        count += opened[r].end - opened[r].start;
    }
    count < SLOTS
}

/// The pairs whose carries go to the signer at this place.
pub(crate) fn held(layout: &Layout, place: usize, signers: usize) -> Vec<usize> {
    let mut pairs = Vec::new();
    for p in 0..layout.pairs() {
        if p % signers == place && hides(layout, p) {
            pairs.push(p);
        }
    }
    pairs
}

/// The field of round 3: a digit for each coefficient of each pair, and then a share for each opened slot.
pub(crate) fn field(layout: &Layout, signers: usize) -> Field {
    assert!(1 <= signers && signers <= 128, "a design admits at most 128 signers to a session with carries");
    let (digits, opened, mut counts) = (SLOTS * layout.pairs(), layout.shown_count(), Vec::new());
    for place in 0..signers {
        counts.push(SLOTS * held(layout, place, signers).len());
    }
    let mut field = Field::products(form(digits, signers), opened, counts);
    field.entry.push(Vector::values(opened));
    field.new_entry.push(Vector::values(opened));
    (field.base, field.digits) = (signers, digits);
    field
}

/// Whether the digits in the message of this place have their form. The caller has tested the lengths.
pub(crate) fn sent_hold(fields: &[Field], parties: &Parties, place: usize, message: &[u8]) -> bool {
    let (mut at, mut all) = (0, true);
    for i in 0..fields.len() {
        let (field, length) = (&fields[i], len(&fields[i].sent_in(parties, place)));
        if field.base > 0 && field.sends(parties, place) {
            all &= holds(&message[at..at + field.entry[0].len()], field.digits, field.base);
        }
        at += length;
    }
    all
}

/// The same for the private part of the reply to this place.
pub(crate) fn handed_hold(fields: &[Field], parties: &Parties, place: usize, private: &[u8]) -> bool {
    let (mut at, mut all) = (0, true);
    for i in 0..fields.len() {
        let (field, length) = (&fields[i], len(&fields[i].private_in(parties, place)));
        if field.base > 0 && field.gets(parties, place) {
            all &= holds(&private[at..at + length], field.held[place], field.base);
        }
        at += length;
    }
    all
}

#[cfg(test)]
mod tests;
