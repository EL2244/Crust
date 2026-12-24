//! Keys on replicated pieces: description, key generation, the check where the row has one, and Load.
mod check;
mod describe;
mod family;
mod keygen;
mod labels;
mod load;
#[cfg(feature = "trial-rows")]
pub mod probe;
/// The files of rime-wider that serve here unchanged: hashes of key generation, and sets of parties. Some of their
/// items have no caller here.
#[allow(dead_code)]
#[path = "../../rime-wider/src/hash.rs"]
mod ramp;
mod record;
#[allow(dead_code)]
#[path = "../../rime-wider/src/sets.rs"]
mod sets;
mod shares;
mod transcript;
#[cfg(feature = "trial-rows")]
pub(crate) mod vectors;

pub use check::Tally;
pub use describe::describe;
pub use describe::enrol;
pub use keygen::Certified;
pub use keygen::KeyGen;
pub use keygen::Next;
pub use keygen::Pending;
pub use keygen::Published;
pub use keygen::Relay;
pub use keygen::Search;
pub use load::load;
pub use record::group;
pub(crate) use shares::Shares;
pub(crate) use shares::words;
