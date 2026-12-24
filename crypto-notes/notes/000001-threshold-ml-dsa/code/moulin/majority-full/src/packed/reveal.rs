//! The reveals of a packed batch (PackedReveal, section 3 of the packed form). Each revealed value hides
//! under a full-degree mask of its own, and the coordinator returns its values as shares to all of S, as
//! shares to the signers W, or in the common part.

/// A kind of reveal, by its mask and by how the coordinator replies, as the table of section 3 of the packed
/// form lists them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub enum Kind {
    /// A square `a * a` under a zero mask. The coordinator returns to S a root of the opened value and the
    /// inverse of that root.
    Square,
    /// Products plus a value less a dealt mask, under a zero mask. The coordinator returns the opened value
    /// to S.
    Masked,
    /// Products alone, under a mixing mask. The coordinator returns the Hadamard transform of the
    /// opened value to S, unit by unit.
    Mixed,
    /// Products that form the nonce, under the unpacking mask of a rounding candidate's mask. The coordinator
    /// returns each slot's value to the signers as a share.
    Nx,
    /// A value under an unpacking mask, as in Keep. The coordinator puts each slot's value in the common
    /// part.
    Tie,
    /// A value under a zero mask, such as the bit `r < P`. The coordinator puts each slot's value in the
    /// common part.
    Good,
}

impl Kind {
    /// Where the values come back: 0 as shares returned to S, 1 as shares returned to W, and 2 in the common
    /// part.
    pub fn side(self) -> usize {
        match self {
            Kind::Square => 0,
            Kind::Masked => 0,
            Kind::Mixed => 0,
            Kind::Nx => 1,
            Kind::Tie => 2,
            Kind::Good => 2,
        }
    }
}

/// One reveal of a round: its kind, and the number of the full-degree mask of each revealed value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reveal {
    pub kind: Kind,
    pub covers: Vec<u32>,
}

// Lists of reveals are freed as they stand, so a reveal has no unused byte.
const _: () = assert!(size_of::<Reveal>() == size_of::<Kind>() + size_of::<Vec<u32>>());

impl Reveal {
    /// The number of revealed values.
    pub fn len(&self) -> usize {
        self.covers.len()
    }

    /// The number of values that come back for packing factor `k`: one for each slot of a value returned to W
    /// or put in the common part, two for each square (the root and its inverse), and one for each other
    /// value.
    pub fn replies(&self, k: usize) -> usize {
        if self.kind.side() > 0 {
            k * self.len()
        } else if self.kind == Kind::Square {
            2 * self.len()
        } else {
            self.len()
        }
    }
}

/// The number of values that come back on each side, and the total number of revealed values.
pub fn counts(reveals: &[Reveal], k: usize) -> ([usize; 3], usize) {
    let (mut sides, mut revealed) = ([0; 3], 0);
    for i in 0..reveals.len() {
        sides[reveals[i].kind.side()] += reveals[i].replies(k);
        revealed += reveals[i].len();
    }
    (sides, revealed)
}
