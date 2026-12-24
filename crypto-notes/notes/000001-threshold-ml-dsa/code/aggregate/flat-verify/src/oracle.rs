//! The SHA-512 calls of a check (moraine-flat.md, section 2; aggregate-proof-system.md, section 3).
//! Module plain writes each input out and hashes it whole. Module quick gives the same words from saved states,
//! several calls at a time.
#[cfg(any(test, not(feature = "vector")))]
mod plain;
#[cfg(not(feature = "vector"))]
pub use plain::*;
#[cfg(feature = "vector")]
mod quick;
#[cfg(feature = "vector")]
pub use quick::*;

#[cfg(test)]
mod tests;
