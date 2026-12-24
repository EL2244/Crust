//! Why a party or the coordinator ends a key generation.
use graupel::Abort as Signing;
use moulin_mpc::error::Abort as Engine;

/// The check that failed. A failed session is over, and none of its values serves again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// The committee is not valid or does not list this party's key, or the host holds a share at this place.
    Committee,
    /// A check of the engine or of the channel. K6, on the bits, coins and tested values, is its MacCheck.
    Engine(Engine),
    /// The norm bit or the key bit is not 1.
    KeyRefused,
    /// The table does not load, or its trial block fails.
    Table(Signing),
    /// One of this uploader's projected values left its width.
    OwnWidth,
    /// K1: the projections of a group of errors are too long.
    LongErrors,
    /// K2: the projection masks are too long.
    LongMasks,
    /// K3: Gamma is far from the key's correlation.
    FarGamma,
    /// K4: a digit sum is too large, or the sums of a claim miss its total.
    FalseClaim,
    /// K5: the dealt shares do not fit the opening key.
    FalseShares,
}

impl Abort {
    /// Whether an honest run can end so, by the engine's rule for its checks. A cheater or the coordinator
    /// can force such an end too, so a new start counts as a run of its own.
    pub fn by_chance(self) -> bool {
        match self {
            Abort::Engine(abort) => abort.by_chance(),
            Abort::Committee | Abort::FalseShares => false,
            _ => true,
        }
    }
}

impl From<Engine> for Abort {
    fn from(abort: Engine) -> Self {
        Abort::Engine(abort)
    }
}

/// Gives the abort unless the check holds.
pub(crate) fn check(abort: Abort, holds: bool) -> Result<(), Abort> {
    if holds { Ok(()) } else { Err(abort) }
}
