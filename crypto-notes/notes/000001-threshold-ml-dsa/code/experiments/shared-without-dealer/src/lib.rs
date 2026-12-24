//! Tells whether pingo is built with no feature, for tests on such a build.
#![forbid(unsafe_code)]

/// Stands for the module of this name, which pingo shows only under the feature parts.
#[allow(dead_code)]
mod hash {
    pub type Seed = ();
}

/// Whether the feature parts is off. The features dealer and lab turn it on.
pub fn bare() -> bool {
    #[allow(unused_imports)]
    use pingo::*;
    size_of::<hash::Seed>() == 0
}
