//! Threshold signing for FAEST′: key generation, presigning and online signing.
//!
//! 1. [`keygen`] gives each of `n` parties a [`KeyShare`] for an ordinary public key.
//! 2. Ahead of time, a committee runs an MPC that makes one-time presignatures for a pool of signers,
//!    normally the whole group. Each signer keeps its secrets in a [`Store`].
//! 3. A quorum of the pool turns a presignature into a signature in two short rounds ([`potluck`]).
//!
//! [`reshare`] refreshes the shares, or moves the key to other holders or another threshold.
//! [`v3`] signs under an unmodified FAEST v3 key, by running the MPC once the message is known.
//!
//! The caller supplies the channels, the MPC, the store and a [rule against reuse](potluck#no-reuse).
//! The MPC, called "the box" here, is any actively secure [`Abb`](tf_mpc::Abb); this crate cannot tell
//! whether it is given one. Its intermediate values are erased only if the program uses
//! [`WipingAllocator`](tf_core::alloc::WipingAllocator). After an error, drop the box and its channels,
//! because other honest parties may have gone on.
//!
//! `docs/protocols/threshold.md` specifies the protocols.
//!
//! # Example
//!
//! Each party of a 2-of-3 group runs these two functions, each with a new `tf_rep3::Rep3` as `abb`.
//! The security proofs need a new box for every key generation and every batch.
//!
//! ```
//! use faest::{EM_128F, Scheme, Variant};
//! use tf_threshold::potluck::{self, Order};
//! use tf_threshold::{KeyShare, MemoryStore, PartySet, Request, keygen};
//!
//! fn make_key(abb: &mut dyn tf_mpc::Abb) -> tf_net::Result<KeyShare> {
//!     let key = keygen::generate(abb, Scheme { params: EM_128F, variant: Variant::Prime }, 2)?;
//!     // A real party saves its share before it confirms.
//!     keygen::confirm(abb.net(), &key)?;
//!     Ok(key)
//! }
//!
//! fn presign_and_sign(abb: &mut dyn tf_mpc::Abb, key: &KeyShare) -> tf_net::Result<()> {
//!     let (everyone, store) = (key.parties(), MemoryStore::new(key));
//!     let batch = potluck::presign(abb, key, &store, &Request::new(everyone, everyone, 1))?;
//!
//!     // The rule against reuse here: only this quorum ever uses this presignature.
//!     let order = Order { sid: store.ready()[0], quorum: PartySet::new([0, 2]), message: b"hello" };
//!     if order.quorum.contains(key.me()) {
//!         let signature = potluck::sign(abb.net(), everyone, key, &store, &batch[0], &order)?;
//!         assert!(key.public_key().verify(b"hello", &signature));
//!     }
//!     Ok(())
//! }
//! # use tf_mpc::clear::Clear;
//! # let keys = tf_net::memory::run(3, |net| make_key(&mut Clear::new(net, [1; 32])).unwrap());
//! # tf_net::memory::run(3, |net| {
//! #     let key = &keys[net.me()];
//! #     presign_and_sign(&mut Clear::new(net, [2; 32]), key).unwrap()
//! # });
//! ```

mod codec;
mod key;
pub mod keygen;
mod node_code;
mod parties;
pub mod potluck;
mod prover;
pub mod reshare;
mod session;
mod sharing;
mod store;
#[cfg(test)]
mod tests;
pub mod v3;

pub use codec::SecretBytes;
pub use key::{Access, KeyShare};
pub use node_code::NodeCode;
pub use parties::{MAX_PARTIES, PartyId, PartySet};
pub use session::{MAX_BATCH, Request, Sid};
pub use store::{MemoryStore, Store};
pub use tf_circuit::rounds::RoundPrice;

/// A checksum of the sources of this crate and of the others in its workspace.
///
/// Two honest builds that differ can reveal the key, even if each is right on its own. So the parties
/// of a session compare this value, and a presignature is refused under any other. It does not cover
/// code that is kept elsewhere; such a backend must [bind](tf_net::Net::bind) its own version.
pub static SOURCE_CHECKSUM: &str = env!("SOURCE_CHECKSUM");
