// One name for the build under test.
#[cfg(feature = "gf128")]
extern crate aggregate_flat_prove as flat_prove;
#[cfg(not(any(feature = "gf128", feature = "gf192")))]
extern crate aggregate_flat_prove_203 as flat_prove;
#[cfg(feature = "gf192")]
extern crate aggregate_flat_prove_registered as flat_prove;
