// One name for the build under test.
#[cfg(feature = "gf128")]
extern crate aggregate_flat_verify as flat_verify;
#[cfg(not(any(feature = "gf128", feature = "gf192")))]
extern crate aggregate_flat_verify_203 as flat_verify;
#[cfg(feature = "gf192")]
extern crate aggregate_flat_verify_registered as flat_verify;
