//! The claims that the verifier's steps hand to the opening, and their split into row and column points.
//! It follows moraine-flat.md, section 6 ("Claims"), and moraine-flat-registered.md, section 3, step 13.
use crate::e::E;
#[cfg(not(feature = "gf128"))]
use crate::e::eq_table;
#[cfg(not(feature = "gf128"))]
use crate::joined;
#[cfg(not(feature = "gf128"))]
use crate::link::BitClaim;
#[cfg(not(feature = "gf128"))]
use crate::pins::Layout;
use alloc::vec::Vec;

/// The weights that a claim puts on the 64 bits of a word.
#[derive(Clone, Debug)]
pub enum BitWeights {
    /// The weight of bit b is eq(point, b), for a point of six coordinates.
    Eq(Vec<E>),
    /// The weight of bit b is X^b, so a word counts as its element of K.
    Word,
}
/// X^b for each b below 64.
#[cfg(not(feature = "gf128"))]
fn powers_of_x() -> Vec<E> {
    let mut all = Vec::with_capacity(64);
    for b in 0..64usize {
        all.push(E::from_k(1 << b))
    }
    all
}
#[cfg(not(feature = "gf128"))]
impl BitWeights {
    /// Returns the 64 weights, the weight of bit b at index b.
    pub fn table(&self) -> Vec<E> {
        match self {
            Self::Eq(p) => eq_table(p),
            Self::Word => powers_of_x(),
        }
    }
    /// Tells whether the weights are for 64 bits.
    fn fits(&self) -> bool {
        match self {
            Self::Eq(p) => p.len() == 6,
            Self::Word => true,
        }
    }
}
/// A claim on the slot oracle (C1) or on C2, where a slot stands for an entry.
///
/// Its value is the sum over slot j, word w and bit b of eq(slot, j) eq(word, w), the weight of b, and that bit.
#[derive(Clone, Debug)]
pub struct Claim {
    /// The slot point.
    pub slot: Vec<E>,
    /// The word point.
    pub word: Vec<E>,
    /// The weights on the bits of a word.
    pub bits: BitWeights,
    /// The claimed value.
    pub value: E,
}
#[cfg(not(feature = "gf128"))]
impl Claim {
    /// Returns the row point and the column point of moraine-flat.md, section 6.
    ///
    /// The row point is the low slot coordinates, then the low word coordinates. The column point is the high word
    /// coordinates, then the high slot coordinates. It returns None if the points or the bit weights have another shape.
    pub fn split(&self, layout: &Layout) -> Option<(Vec<E>, Vec<E>)> {
        if self.slot.len() != layout.slot_bits || self.word.len() != layout.word_bits || !self.bits.fits() {
            return None;
        }
        let (slot, word) = (layout.row_slot_bits, layout.word_bits - layout.column_word_bits);
        Some((joined(&self.slot[..slot], &self.word[..word]), joined(&self.word[word..], &self.slot[slot..])))
    }
}
/// The sample of C1, or of C2 with entries in place of slots.
///
/// Its value is the sum over slot j and word w of eq(slot, j) eq(word, w) times the word as an element of K.
#[derive(Clone, Debug)]
pub struct Sample {
    /// The slot point.
    pub slot: Vec<E>,
    /// The word point.
    pub word: Vec<E>,
    /// The claimed value.
    pub value: E,
}
/// Returns two claims for a commitment that no Boolean half reads: the sample with weights X^b, then the link's claim.
///
/// In the half form these are the two claims on C1, whose slots are the plane blocks alone. In the registered form
/// they are the first two of the three claims on C2.
#[cfg(not(feature = "gf128"))]
pub fn half_claims(link: &BitClaim, sample: &Sample) -> Vec<Claim> {
    let on_bits = Claim {
        slot: link.slot.clone(),
        word: link.word.clone(),
        bits: BitWeights::Eq(link.bit.clone()),
        value: link.value,
    };
    let on_words = Claim {
        slot: sample.slot.clone(),
        word: sample.word.clone(),
        bits: BitWeights::Word,
        value: sample.value,
    };
    let mut both = Vec::new();
    both.push(on_words);
    both.push(on_bits);
    both
}
