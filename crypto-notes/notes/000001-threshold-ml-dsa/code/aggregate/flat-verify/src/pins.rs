//! The pinned parameters of each class, fixed at build time so that nothing is searched at run time.
//! The feature gf128 takes the whole forms at category 1 (moraine-flat.md, section 7).
//! The feature gf256 takes category 3 (moraine-flat.md, section 9) and the registered form.
//! The feature gf192 takes the registered form alone (moraine-flat-registered.md, section 4).
//! The digest's digits follow moraine-flat-registered.md, section 1.
#[cfg(feature = "gf128")]
mod level1;
#[cfg(feature = "gf128")]
pub use level1::*;
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
mod level3;
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
pub use level3::*;
#[cfg(not(feature = "gf128"))]
mod limits;
#[cfg(not(feature = "gf128"))]
mod registered;
#[cfg(not(feature = "gf128"))]
pub use registered::*;

use crate::fp;
use crate::mldsa::L;
use crate::planes::DIGEST_PLACES;
use crate::planes::RANGE_PLANES;
use crate::primes::DIGIT_BITS;

/// A list of at most N values, held by value.
#[derive(Clone, Copy, Debug)]
pub struct Few<T, const N: usize> {
    /// The values, and after them entries that nothing reads.
    pub items: [T; N],
    /// The count of values.
    pub len: usize,
}
impl<T: Copy, const N: usize> Few<T, N> {
    /// The list of 1 to N values. Tests change a class with it.
    pub fn of(values: &[T]) -> Self {
        let mut items = [values[0]; N];
        items[..values.len()].copy_from_slice(values);
        Self { items, len: values.len() }
    }
}
impl<T, const N: usize> core::ops::Deref for Few<T, N> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.items[..self.len]
    }
}
/// What an object proves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// Each slot holds a signature that Vf- accepts, with its hashes.
    Whole,
    /// Each slot holds short (z, r) that meet the lattice relation, and each w1 travels in the object.
    /// Acceptance does not show that a signature exists (moraine-flat.md, section 3).
    Half,
}
/// How ct travels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rounding {
    /// The digest drops low bits, and error slots after the signers' slots make up for them.
    Rounded,
    /// The digest keeps every bit and uses no error slot.
    Unrounded,
    /// The object has no ct, and the proof has no part over F'.
    Absent,
}
/// How the digest cuts a slot's places into digits, and how error digits make up for the bits that a rounded ct drops.
#[derive(Clone, Copy, Debug)]
pub struct Digits {
    /// The digest has 2^log_ciphertexts ciphertexts, and each takes 16 digits of every coefficient.
    pub log_ciphertexts: usize,
    /// Places in a digit.
    pub bits: usize,
    /// Low bits that a rounded ct drops from each half.
    pub dropped: [u32; 2],
    /// The half (0 or 1) and the weight of each group of 16 error digits of one ciphertext.
    /// A half's groups cover its dropped bits, and the last weight keeps the range close to them.
    pub errors: Few<(usize, u64), 13>,
}
/// The error digits of seven places, with the last weight of each half.
const fn sevens(first: u64, second: u64) -> Few<(usize, u64), 13> {
    let low = [(0, 1), (0, 1 << 7), (0, first)];
    let high = [(1, 1), (1, 1 << 7), (1, 1 << 14), (1, 1 << 21), (1, second)];
    let ([a, b, c], [d, e, f, g, h], o) = (low, high, (0, 0));
    Few { items: [a, b, c, d, e, f, g, h, o, o, o, o, o], len: 8 }
}
/// The error digits of four places.
const FOURS: Few<(usize, u64), 13> = Few {
    items: [
        (0, 1),
        (0, 1 << 4),
        (0, 1 << 8),
        (0, 1 << 12),
        (0, 30_584),
        (1, 1),
        (1, 1 << 4),
        (1, 1 << 8),
        (1, 1 << 12),
        (1, 1 << 16),
        (1, 1 << 20),
        (1, 1 << 24),
        (1, 1 << 28),
    ],
    len: 13,
};
impl Digits {
    /// The digits of a class with 2^n slots.
    /// More slots add more noise, so larger classes drop fewer bits or cut smaller digits.
    pub const fn of(n: usize) -> Self {
        if n <= 10 {
            Self { log_ciphertexts: 0, bits: 7, dropped: [19, 33], errors: sevens(4_000, 65_523_616) }
        } else if n <= 12 {
            Self { log_ciphertexts: 0, bits: 7, dropped: [17, 30], errors: sevens(904, 6_340_996) }
        } else {
            Self { log_ciphertexts: 1, bits: 4, dropped: [19, 32], errors: FOURS }
        }
    }
    /// The number of ciphertexts in the digest.
    pub const fn ciphertexts(&self) -> usize {
        1 << self.log_ciphertexts
    }
    /// Bits of a digit's number: four within its ciphertext, then the ciphertext.
    pub const fn log_count(&self) -> usize {
        DIGIT_BITS + self.log_ciphertexts
    }
    /// Error digits of a rounded digest.
    pub const fn error_count(&self) -> usize {
        self.errors.len << self.log_count()
    }
    /// Digits that an error slot holds.
    /// They lie on the planes of z, which no other check reads in a slot with no key.
    pub const fn in_error_slot(&self) -> usize {
        L * RANGE_PLANES / self.bits
    }
    /// Slots that hold the error digits.
    pub const fn error_slots(&self) -> usize {
        self.error_count().div_ceil(self.in_error_slot())
    }
    /// Whether every place has a digit and the ciphertexts' halves take distinct powers of X below X^4.
    /// X^4 lies at or below the degree of F' in every build.
    /// It also requires each dropped count below the bits of p, and error digits that reach every dropped value.
    const fn keeps_limits(&self) -> bool {
        if self.log_ciphertexts > 1 || self.bits > 7 {
            return false;
        }
        let (mut reach, mut g) = ([0; 2], 0);
        while g < self.errors.len {
            let (half, weight) = self.errors.items[g];
            if half > 1 || weight > reach[half] + 1 {
                return false;
            }
            reach[half] += weight * ((1 << self.bits) - 1);
            g += 1
        }
        let [first, second] = self.dropped;
        DIGEST_PLACES <= self.bits << self.log_count()
            && first < fp::BITS
            && second < fp::BITS
            && reach[0] + 1 >= 1 << first
            && reach[1] + 1 >= 1 << second
    }
}
/// A commitment that the opening makes on its way: rows of 2^fold elements, at an inverse rate of 2^log_inv_rate.
#[derive(Clone, Copy, Debug)]
pub struct Level {
    /// Variables that the boundary before this level folds.
    pub fold: usize,
    /// The code has rate 2^-log_inv_rate.
    pub log_inv_rate: usize,
    /// Queries to this level.
    pub queries: usize,
}
/// How a commitment lays out its table of slots and words (moraine-flat.md, section 6).
/// A row's index holds the low bits of the slot, then the low bits of the word.
/// A column's number holds the high bits of the word, then the other bits of the slot.
#[derive(Clone, Copy, Debug)]
pub struct Layout {
    /// Slot coordinates.
    pub slot_bits: usize,
    /// Word coordinates of a slot.
    pub word_bits: usize,
    /// Low slot bits in a row's index.
    pub row_slot_bits: usize,
    /// High word bits in a column's number.
    pub column_word_bits: usize,
    /// The first word_blocks values of the high word bits are committed. The words past them are zero.
    pub word_blocks: usize,
}
impl Layout {
    /// Row variables: the low slot bits and the low word bits.
    pub const fn log_rows(&self) -> usize {
        self.row_slot_bits + self.word_bits - self.column_word_bits
    }
    /// Column variables: the high word bits and the high slot bits.
    pub const fn log_columns(&self) -> usize {
        self.slot_bits + self.word_bits - self.log_rows()
    }
}
/// The shape of C1, the slot oracle, and the schedule of its opening.
#[derive(Clone, Copy, Debug)]
pub struct Schedule {
    /// A row's index holds this many low bits of the slot, then the low bits of the word.
    pub row_slot_bits: usize,
    /// A column's number holds this many high bits of the word, then the other bits of the slot.
    pub column_word_bits: usize,
    /// The first word_blocks values of the high word bits are committed. The words past them are zero.
    pub word_blocks: usize,
    /// C1's code has rate 2^-log_inv_rate.
    pub log_inv_rate: usize,
    /// Queries to C1.
    pub queries: usize,
    /// The levels after C1, in order.
    pub levels: Few<Level, 3>,
    /// One entry more than the levels: a boundary's grinding bits, or with gf128 its grinding value g + 64 e.
    pub grinding: Few<u32, 4>,
}
/// The pinned parameters of one class.
#[derive(Clone, Copy, Debug)]
pub struct Pin {
    /// The system byte, which enters the heads of st and of every round.
    pub byte: u8,
    /// What the class's objects prove.
    pub form: Form,
    /// How the class's ct travels.
    pub digest: Rounding,
    /// The class has 2^n slots.
    pub n: usize,
    /// The link has 2^row_bits rows.
    pub row_bits: usize,
    /// Grinding bits before tf, rho and rho'.
    pub grind_first: u32,
    /// Grinding bits before eta and tau.
    pub grind_roots: u32,
    /// C1's shape and the schedule of its opening.
    pub opening: Schedule,
}
impl Form {
    /// Words of a slot in C1, as a power of two: the whole slot, or the half form's plane block alone.
    pub const fn log_words(self) -> usize {
        match self {
            Self::Whole => 13,
            Self::Half => 10,
        }
    }
}
impl Pin {
    /// The digest's digits, which the number of slots fixes.
    pub const fn digits(&self) -> Digits {
        Digits::of(self.n)
    }
    /// C1's layout.
    pub const fn layout(&self) -> Layout {
        Layout {
            slot_bits: self.n,
            word_bits: self.form.log_words(),
            row_slot_bits: self.opening.row_slot_bits,
            column_word_bits: self.opening.column_word_bits,
            word_blocks: self.opening.word_blocks,
        }
    }
    /// C1's columns have 2^log_rows words.
    pub const fn log_rows(&self) -> usize {
        self.layout().log_rows()
    }
    /// C1 has 2^log_columns columns, committed or not.
    pub const fn log_columns(&self) -> usize {
        self.layout().log_columns()
    }
    /// Slots in use for s signers: the signers, then the error slots of a rounded digest.
    pub const fn slots(&self, s: usize) -> usize {
        match self.digest {
            Rounding::Rounded => s + self.digits().error_slots(),
            Rounding::Unrounded | Rounding::Absent => s,
        }
    }
    /// Whether objects of this class have ct, matrices, addresses and a part over F'.
    pub const fn digested(&self) -> bool {
        !matches!(self.digest, Rounding::Absent)
    }
}
/// The class of a kind for s signers: the first in `PINS` whose 2^n slots hold the signers and their error slots.
/// None if s is zero or no class has room.
#[cfg(not(feature = "gf192"))]
pub fn pin(kind: Kind, s: usize) -> Option<Pin> {
    for i in 0..PINS.len() {
        let p = PINS[i];
        if p.kind() == kind && s >= 1 && s <= 1 << p.n && p.slots(s) <= 1 << p.n {
            return Some(p);
        }
    }
    None
}

/// A level, written short in the tables.
const fn level(fold: usize, log_inv_rate: usize, queries: usize) -> Level {
    Level { fold, log_inv_rate, queries }
}
/// The levels after C1 and the grinding at the boundaries, as `Schedule` holds them.
type Steps = (Few<Level, 3>, Few<u32, 4>);
const NO_LEVEL: Level = level(0, 0, 0);
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
const fn none(g: u32) -> Steps {
    (Few { items: [NO_LEVEL; 3], len: 0 }, Few { items: [g, 0, 0, 0], len: 1 })
}
#[cfg(not(feature = "gf192"))]
const fn one(a: Level, [g, h]: [u32; 2]) -> Steps {
    (Few { items: [a, NO_LEVEL, NO_LEVEL], len: 1 }, Few { items: [g, h, 0, 0], len: 2 })
}
const fn two(a: Level, b: Level, [g, h, i]: [u32; 3]) -> Steps {
    (Few { items: [a, b, NO_LEVEL], len: 2 }, Few { items: [g, h, i, 0], len: 3 })
}
#[cfg(not(feature = "gf128"))]
const fn three(a: Level, b: Level, c: Level, g: [u32; 4]) -> Steps {
    (Few { items: [a, b, c], len: 3 }, Few { items: g, len: 4 })
}

#[cfg(test)]
mod tests;
