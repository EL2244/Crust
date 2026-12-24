//! Wiped values, from moulin-core.
pub use moulin_core::secret::*;

/// Overwrites a seed that came by value, whose place lies outside the frames that a step wipes.
pub fn erase(seed: &mut [u8; 64]) {
    *seed = [0; 64];
    core::hint::black_box(&*seed);
}
