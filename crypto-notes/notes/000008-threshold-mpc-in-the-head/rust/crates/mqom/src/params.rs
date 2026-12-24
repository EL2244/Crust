//! Parameter sets (Tables 7 and 8).

use crate::field::Field;

/// The number of unknowns, which lie in GF(16).
pub const VARIABLES: usize = 64;

/// The length of the secret solution in bytes.
pub const KEY_BYTES: usize = VARIABLES / 2;

/// The number of repetitions, the last ones, whose answers stay hidden until there is a message.
pub const HIDDEN: usize = 2;

/// A parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    /// The number of repetitions.
    pub tau: usize,
    /// The depth of each tree, which has `2^depth` leaves.
    pub depth: usize,
    /// The extension field.
    pub field: Field,
    /// The grinding parameter `w`.
    pub grinding: u32,
}

tf_core::spare!(Params { tau, depth, field, grinding });

/// MQOM3-L1-gf16-fast-ct.
pub const FAST: Params = Params { tau: 17, depth: 8, field: Field::Gf256, grinding: 9 };

/// MQOM3-L1-gf16-short-ct.
pub const SHORT: Params = Params { tau: 12, depth: 11, field: Field::Gf65536, grinding: 8 };

impl Params {
    /// Both sets.
    pub const ALL: [&'static Self; 2] = [&FAST, &SHORT];

    /// The name, as in the specification but without the prefix `MQOM3-L1-`.
    pub const fn name(&self) -> &str {
        match self.field {
            Field::Gf256 => "gf16-fast-ct",
            Field::Gf65536 => "gf16-short-ct",
        }
    }

    /// The number of leaves of one tree.
    pub const fn leaves(&self) -> usize {
        1 << self.depth
    }

    /// The number of equations over the extension field.
    pub const fn equations(&self) -> usize {
        VARIABLES / self.field.nibbles()
    }

    /// The number of field elements in 128 bits, which is the length of an answer.
    pub const fn eta(&self) -> usize {
        128 / self.field.bits()
    }

    /// The number of 128-bit entries in the table of a presignature.
    pub const fn table_rows(&self) -> usize {
        self.tau * self.depth + 1
    }

    /// The length of a signature in bytes.
    pub const fn signature_bytes(&self) -> usize {
        32 + 16 + 4 + self.tau * (16 * self.depth + 32 + 16 + 16)
    }
}
