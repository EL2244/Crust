//! The outer proof (outer proof, sections 1, 3, 4 and 7).

pub(crate) mod embed;
pub(crate) mod keccak_layers;
pub(crate) mod lincheck;
pub(crate) mod opening;
pub(crate) mod params;
pub(crate) mod points;
pub(crate) mod rounds;
/// The transcript and the opening, for the flat form.
pub mod shared;
pub(crate) mod steps;
#[cfg(test)]
mod tests;
