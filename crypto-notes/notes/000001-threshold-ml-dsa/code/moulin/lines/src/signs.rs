//! The public signs: one bit for each line and each of its points, expanded from a joint coin. The coin must open only
//! after all secret signs are fixed.
use crate::hash;
use crate::profile::Profile;

impl Profile {
    /// The bytes that hold the bits of the lines (a; b, c) with fixed a and b on one level.
    pub const fn row_bytes(&self) -> usize {
        (self.prime + 7) / 8
    }

    /// The bytes of one direction.
    pub const fn direction_bytes(&self) -> usize {
        self.levels * self.prime * self.row_bytes()
    }

    /// The bytes of all directions.
    pub const fn public_bytes(&self) -> usize {
        self.directions * self.direction_bytes()
    }

    /// The first byte of the row of direction a, level k and offset b.
    pub fn row(&self, a: usize, k: usize, b: usize) -> usize {
        self.direction_bytes() * a + self.row_bytes() * (self.prime * k + b)
    }
}

/// The public signs of a block, direction after direction.
pub fn expand(profile: &Profile, session: &[u8], coin: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(profile.public_bytes());
    for a in 0..profile.directions {
        out.extend_from_slice(&hash::signs(session, coin, a as u16, profile.direction_bytes()));
    }
    out
}

/// Bit c of the row that starts at this byte. It is 1 where the point enters line c negated.
#[inline(always)]
pub fn bit(public: &[u8], row: usize, c: usize) -> u64 {
    (public[row + c / 8] >> (c % 8) & 1) as u64
}
