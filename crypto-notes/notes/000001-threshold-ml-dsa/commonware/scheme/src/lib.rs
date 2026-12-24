//! Certificate schemes for Simplex on ML-DSA-65 votes.
//!
//! A vote is a stock, deterministic ML-DSA-65 signature, and a certificate is the list of a quorum's
//! votes. [`simplex::Scheme`] and [`aggregation::Scheme`] implement Commonware's certificate traits
//! over [`Voters`], the committee of one term. The bytes and checks are those of `chain-core`.

pub mod aggregation;
pub mod backend;
mod digest;
mod keys;
mod list;
#[cfg(feature = "mocks")]
pub mod mocks;
pub mod simplex;
mod traits;
mod voters;

#[cfg(feature = "aws-lc")]
pub use backend::AwsLc;
#[cfg(feature = "mocks")]
pub use backend::RustCrypto;
pub use backend::{Backend, Plain};
pub use digest::{Digest48, Shake48};
pub use keys::{Signature, VoteKey, VoteSecret};
pub use list::List;
pub use voters::{Party, Voters};
