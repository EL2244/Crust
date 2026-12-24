//! The prover's side of term lists: extraction from the matrices and the packed form. The lists' meaning and
//! their check against the matrices are in the circuits crate, whose items are re-exported here.
pub use circuits::outer::terms::*;

/// Extraction of a list from the explicit matrices.
mod extract;
/// The packed form.
mod pack;
pub use extract::*;
pub use pack::Pack;
