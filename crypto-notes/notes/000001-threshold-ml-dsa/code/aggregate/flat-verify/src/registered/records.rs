//! The records of moraine-flat-registered.md, section 2, for the registered form.
//! Row y0 has one record, a little-endian integer of 16 words that holds each true value `V_y0[t]`.
//! The record holds `V_y0[t]` as a remainder rm_t and a quotient qt_t by md_t.
//! The modulus md_t is q for the nine values over F and p for the five over F'.
//! Word 7 of C2's entry i + 16 y0 is word i of record y0 (section 3, step 6).
use super::DIGEST_BITS;
use super::RING_BITS;
use crate::fp;
use crate::fq;

/// The count of words in a record.
pub const WORDS: usize = 16;
/// A record as its words, lowest word first.
pub type Record = [u64; WORDS];
/// The first bit of the quotients: the start of the first whole word after the remainders, which end at bit 412.
const QUOTIENTS_AT: usize = 448;
/// The widths of a quotient over F and over F'.
const QUOTIENT_BITS: [usize; 2] = [35, 26];

/// A field of a record: its first bit and its width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field {
    /// The index of the field's lowest bit in the record.
    pub at: usize,
    /// The width of the field in bits.
    pub bits: usize,
}
/// Returns md_t: q for t below 9 and p from 9 on.
pub const fn modulus(t: usize) -> u64 {
    if t < fq::DEGREE { fq::Q as u64 } else { fp::P }
}
/// Returns the field of rm_t: 23 bits at bit 23 t for t below 9, else 41 bits at bit 207 + 41 (t - 9).
pub const fn remainder(t: usize) -> Field {
    if t < fq::DEGREE {
        Field { at: RING_BITS * t, bits: RING_BITS }
    } else {
        Field { at: RING_BITS * fq::DEGREE + DIGEST_BITS * (t - fq::DEGREE), bits: DIGEST_BITS }
    }
}
/// Returns the field of qt_t: 35 bits at bit 448 + 35 t for t below 9, else 26 bits at bit 763 + 26 (t - 9).
pub const fn quotient(t: usize) -> Field {
    let [over_f, over_fp] = QUOTIENT_BITS;
    if t < fq::DEGREE {
        Field { at: QUOTIENTS_AT + over_f * t, bits: over_f }
    } else {
        Field { at: QUOTIENTS_AT + over_f * fq::DEGREE + over_fp * (t - fq::DEGREE), bits: over_fp }
    }
}

#[cfg(test)]
mod tests;
