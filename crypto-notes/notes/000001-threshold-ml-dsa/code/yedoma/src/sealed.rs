//! The sealed form (section 10). It bears copies and repeated draws while, on each name, the guards that are corrupt or
//! copied number under T for a fixed online set, under 2T - M for a free one, and M - kappa at most under lean seals.
use crate::gates::Builder;
use crate::profile::Profile;
use seed_engine::Set;
use seed_engine::program::Parties;

/// The seal on Low, as a rule that tests leave out.
pub const SEAL_LOW: u64 = 1 << 13;

/// Which places are sealed, by the engine's section 12. A sealed, flat and fixed profile seals Low too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seals {
    /// None, in the plain form.
    None = 0,
    /// All not whole from the guards, but for round 1 outside runs and a run's openings just after a Verdict.
    All = 1,
    /// The same, but for packed places of batches and of key generation.
    Lean = 3,
}

impl Seals {
    /// From the flags above the low three. Other values give a profile with other bytes.
    pub(crate) fn of(flags: u8) -> Seals {
        match flags {
            1 => Seals::All,
            3 => Seals::Lean,
            _ => Seals::None,
        }
    }
}

impl Profile {
    /// Whether it takes the sealed form.
    pub fn sealed(&self) -> bool {
        self.seals != Seals::None
    }

    /// The same profile with these seals and no round of approval.
    pub fn under(&self, seals: Seals) -> Profile {
        Profile { seals, approval: false, ..*self }
    }

    /// A sealed profile has no round of approval, and a lean one has slots.
    pub(crate) fn seals_fit(&self) -> bool {
        !(self.sealed() && self.approval) && (self.seals != Seals::Lean || self.slots > 1)
    }

    /// The guards open the coins and X.
    pub(crate) fn guarded(&self, parties: Parties, guards: Set) -> Parties {
        if self.sealed() { Parties { narrow: guards, ..parties } } else { parties }
    }

    pub(crate) fn guard(&self, c: &mut Builder, guards: Set) {
        if self.sealed() {
            c.program.guard(guards, self.seals == Seals::Lean);
            c.guards = if self.slots == 1 { guards } else { 0 };
        }
    }
}
