//! The inner proof's definitions (aggregate-inner-proof.md): the key table and its parameters, the program of
//! the ring check, the arithmetic table with its recorder and checks, the link's factors and wiring, the
//! extractable digest in its module or ring form, the pinned classes, a class's data and its round errors.
//! The builds with the feature wide hold all of them; the flat forms use the ring check's constants and the
//! digest's shape alone.

#[cfg(feature = "wide")]
pub mod arithmetic;
pub mod digest;
#[cfg(feature = "wide")]
pub mod errors;
#[cfg(feature = "wide")]
pub mod key_table;
#[cfg(feature = "wide")]
pub mod link;
#[cfg(all(test, feature = "wide"))]
mod meaning;
#[cfg(feature = "module")]
pub mod module_digest;
#[cfg(feature = "wide")]
pub mod pins;
#[cfg(feature = "wide")]
pub mod recorder;
pub mod ring_check;
#[cfg(not(feature = "module"))]
pub mod ring_digest;
#[cfg(feature = "wide")]
pub mod system;
#[cfg(feature = "wide")]
pub mod terms;
#[cfg(all(test, feature = "wide"))]
mod tests;
