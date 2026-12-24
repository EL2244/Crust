//! What the signers must weigh (scheme, section 1).

use core::num::NonZeroU64;

/// What the signers must weigh.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Need {
    /// More than the fraction a/b of the total weight, with a < b.
    MoreThan(u32, u32),
    /// At least this weight.
    AtLeast(NonZeroU64),
}

impl Need {
    /// Whether the need is well formed.
    pub(crate) fn valid(self) -> bool {
        match self {
            Self::MoreThan(a, b) => a < b,
            Self::AtLeast(_) => true,
        }
    }
    /// Whether the weight w of the total t meets the need. A malformed need is never met.
    pub(crate) fn met(self, w: u64, t: u64) -> bool {
        match self {
            Self::MoreThan(a, b) => a < b && u128::from(w) * u128::from(b) > u128::from(t) * u128::from(a),
            Self::AtLeast(x) => w >= crate::number(x),
        }
    }
}
