//! The lies of key generation, for helpers that serve both builds.
use nunatak_stateless::keygen::Party;

#[cfg(feature = "cheat")]
pub use nunatak_stateless::keygen::Lie;

/// The library as it ships has no lie.
#[cfg(not(feature = "cheat"))]
#[derive(Clone, Copy, Debug)]
pub enum Lie {}

/// Makes a party of key generation tell a lie.
#[cfg(feature = "cheat")]
pub fn tell(party: &mut Party, lie: Lie) {
    party.cheat(lie);
}

/// With no lie there is nothing to tell.
#[cfg(not(feature = "cheat"))]
pub fn tell(_: &mut Party, lie: Lie) {
    match lie {}
}
