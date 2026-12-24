//! What the signing step reads for each profile. The variance of the nonce sets the window of the rejection test and the
//! thresholds of its noise, and the profile's share of normal noise sets the dithers.
use moulin_core::dist::THRESHOLDS;
use moulin_core::gauss::widths::Gaussian;
use moulin_core::params::{KeyDist, Params};

use crate::profile::{D18, D35, Profile};

/// A profile with its parameters of the signing step. Keys, scales and the key test are those of majority Moulin.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Suite {
    /// The distribution of the nonces.
    pub profile: Profile,
    /// The parameters, whose number names the suite in a task.
    pub params: Params,
    /// The thresholds of the digits of the noise E at the profile's variance.
    pub thresholds: [u64; THRESHOLDS.len()],
}

/// 18 directions. The window serves the bound B = 0.051993 on the shift, and the dithers are those of majority Moulin.
pub const SUITE_18: Suite = Suite {
    profile: D18,
    params: Params {
        id: 18,
        signers: 128,
        key: KeyDist::Fips204,
        scales: [5, 20],
        lifts: [196_608, 49_152],
        widths: [129_339, 20_477],
        caps: [181_888, 3_184_000_000],
        window: [1_348_691_429_588, 10_692_616_742_653],
        margin: 122,
        dithers: [Gaussian::plus(20, 715 << 44), Gaussian::plus(19, 925 << 41)],
    },
    thresholds: [
        35_171_180_431_874,
        35_157_988_778_625,
        35_131_605_498_088,
        35_078_839_144_703,
        34_973_308_099_424,
        34_762_259_299_995,
        34_340_268_004_762,
        33_497_135_030_854,
        31_817_640_115_096,
        28_512_002_006_738,
        22_302_893_581_649,
        14_593_915_081_228,
        2_585_452_528_077,
    ],
};

/// 35 directions. The window serves the bound B = 0.054455, and the honest dithers add up to a wider whole.
pub const SUITE_35: Suite = Suite {
    profile: D35,
    params: Params {
        id: 35,
        signers: 128,
        key: KeyDist::Fips204,
        scales: [5, 20],
        lifts: [196_608, 49_152],
        widths: [172_539, 41_236],
        caps: [181_888, 3_184_000_000],
        window: [1_288_059_903_825, 10_805_795_590_743],
        margin: 122,
        dithers: [Gaussian::plus(20, 506 << 45), Gaussian::plus(19, 505 << 43)],
    },
    thresholds: [
        35_169_901_046_125,
        35_155_430_008_313,
        35_126_487_966_962,
        35_068_604_158_426,
        34_952_838_734_651,
        34_721_325_432_219,
        34_258_439_147_933,
        33_333_787_853_718,
        31_493_414_357_675,
        27_882_808_206_866,
        21_184_173_587_000,
        12_685_793_914_977,
        1_985_080_093_353,
    ],
};

mod sealed {
    /// The mark of an admitted suite.
    pub trait Sealed {}
}

impl sealed::Sealed for Of18 {}

impl sealed::Sealed for Of35 {}

/// A suite as a type. A party accepts a suite by naming its type, so no task can choose another. The trait is sealed,
/// since a task names a suite by its number alone and no call tests its window, dithers or thresholds.
pub trait Accepted: sealed::Sealed {
    /// The suite.
    const SUITE: Suite;
}

/// The suite of 18 directions.
pub struct Of18;

impl Accepted for Of18 {
    const SUITE: Suite = SUITE_18;
}

/// The suite of 35 directions.
pub struct Of35;

impl Accepted for Of35 {
    const SUITE: Suite = SUITE_35;
}

/// Opens the trait to suites of tests.
#[cfg(feature = "testing")]
pub use sealed::Sealed as Testing;

#[cfg(test)]
mod tests;
