//! What a block fixes: the distribution of its nonces, the constants of the signing step at their variance, and the
//! grouping of copies in its layout.
use moulin_core::dist::THRESHOLDS;
use moulin_core::params::{FIPS_LARGE, FIPS_SMALL, Params};
use moulin_lines::profile::{D18, Profile};
use moulin_lines::suite::SUITE_18;
use moulin_mpc::error::{Abort, check};
use moulin_unaided::committee::{BLOCKS, WIDE_BLOCKS};
use moulin_unaided::{Committee, GroupKey};

/// Key set 5, for up to 40 signers. Scales, dithers and the key test are those of a batch, and the window serves the bound
/// B = 0.051993 on the shift.
pub const SMALL: Params = Params { id: 5, window: [1_348_691_429_588, 10_692_616_742_653], ..FIPS_SMALL };

/// Key set 6, for up to 128 signers, with B = 0.062391.
pub const LARGE: Params = Params { id: 6, window: [1_616_696_263_796, 10_192_341_052_131], ..FIPS_LARGE };

/// The thresholds of the digits of the noise E at the variance of 18 directions.
pub(crate) const NOISE: [u64; THRESHOLDS.len()] = SUITE_18.thresholds;

/// The parameters of a key set for blocks, if it serves this many signers. A key keeps its set, so it meets one of them.
fn params(set: u8, signers: usize) -> Option<Params> {
    if set == BLOCKS && signers <= SMALL.signers as usize {
        Some(SMALL)
    } else if set == WIDE_BLOCKS && signers <= LARGE.signers as usize {
        Some(LARGE)
    } else {
        None
    }
}

/// C1: the parameters, if the key is this committee's and the indices name a quorum that a key set for blocks serves.
pub(crate) fn serving(committee: &Committee, key: &GroupKey, signers: &[u8]) -> Result<Params, Abort> {
    check(Abort::Task, key.committee == committee.hash() && committee.is_quorum(signers))?;
    match params(committee.set(), signers.len()) {
        Some(params) => Ok(params),
        None => Err(Abort::Task),
    }
}

mod sealed {
    pub trait Sealed {}
}

/// A suite as a type. A party accepts a suite by naming its type, so no task can choose another.
pub trait Suite: sealed::Sealed + Send + Sync {
    /// The grid, the lines, their weights and the attempts of a block.
    const PROFILE: Profile;
    /// The full stacks that one triple of copies serves.
    const STACKS: usize;
}

/// The suite of the specification: 18 directions, 238 attempts, and a triple of copies for each six stacks.
pub struct Eighteen;

impl sealed::Sealed for Eighteen {}

impl Suite for Eighteen {
    const PROFILE: Profile = D18;
    const STACKS: usize = 6;
}

/// Ten attempts on a small grid with about the same variance, for tests. No theorem covers its nonces.
#[cfg(any(test, feature = "insecure-engine"))]
pub struct Ten;

#[cfg(any(test, feature = "insecure-engine"))]
impl sealed::Sealed for Ten {}

#[cfg(any(test, feature = "insecure-engine"))]
impl Suite for Ten {
    const PROFILE: Profile = Profile {
        prime: 53,
        levels: 14,
        directions: 11,
        mixed: 5,
        counts: [30, 20, 24],
        weights: [[128, 0, 0, 0, 0, 0], [256, 0, 128, 0, 0, 0], [128, 0, 256, 0, 0, 0]],
        lengths: [[10, 0, 0, 0, 0, 0], [1, 3, 6, 0, 0, 0], [6, 3, 1, 0, 0, 0]],
        own_short: 40,
        own_long: 72,
        attempts: 10,
        variance: 477_229_291_584,
        noise: 165,
    };
    const STACKS: usize = 1;
}

#[cfg(test)]
mod tests;
