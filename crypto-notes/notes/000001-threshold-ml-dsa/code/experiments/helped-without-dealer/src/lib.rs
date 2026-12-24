//! Tells whether glaze-helped is built with no feature, for tests on such a build.
#![forbid(unsafe_code)]

/// Stands for the module of this name in the engine of pingo, which only its feature dealer shows.
#[allow(dead_code)]
mod ext {
    pub type Ext = ();
}

/// Whether the feature dealer is off in both crates. The feature lab turns it on.
pub fn bare() -> bool {
    #[allow(unused_imports)]
    use pingo::engine::*;
    size_of::<ext::Ext>() == 0 && glaze_helped::rows::DEALT_ROWS.len() == 2
}
