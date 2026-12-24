//! Threshold signing under the unchanged verifier of MQOM 3.0.
//!
//! 1. [`generate`] gives each of `n` parties a [`KeyShare`] for an ordinary public key.
//! 2. Ahead of time, all parties run [`presign`], an MPC that makes one-time presignatures. Each
//!    signer keeps its secret in a [`Store`].
//! 3. A quorum turns a presignature into a signature in two rounds, [`round1`] and [`round2`].
//!
//! The MPC, called the box here, is any actively secure [`Abb`](tf_mpc::Abb) of note 000006, new for
//! each run. A presignature that gets the consent of two quorums for different messages reveals the
//! key. Each batch is therefore made under a [`Rule`] that round 1 applies. The conditions on
//! channels, stores and randomness are those of Potluck, the protocol of that note. Intermediate
//! values are erased only if the program uses [`WipingAllocator`](tf_core::alloc::WipingAllocator).
//! Rows, lanes and planes are as in [`tf_mpc`].

mod aes;
mod answer;
mod coordinator;
mod forest;
mod key;
#[cfg(test)]
mod mask_tests;
mod presign;
mod quadratic;
mod record;
mod rule;
mod session;
mod sharing;
mod sign;
mod store;
#[cfg(test)]
mod view_tests;

pub use key::{KeyShare, confirm, generate, split};
pub use presign::{Presignature, presign};
pub use rule::Rule;
pub use session::Request;
pub use sharing::Share;
pub use sign::{Order, Ticket, default_quorum, round1, round2, sign};
pub use store::MemoryStore;
pub use tf_threshold::{PartyId, PartySet, RoundPrice, SecretBytes, Sid, Store};

use tf_core::{BitMatrix, Gf128, ct};
use tf_net::Error;

/// Checksums of the sources of this workspace and of that of note 000006. The parties of a
/// run compare them, and a presignature is refused under any others.
pub static SOURCES: [&str; 2] = [env!("SOURCE_CHECKSUM"), tf_threshold::SOURCE_CHECKSUM];

type Sources<'a> = [&'a [u8]; 2];

/// [`SOURCES`], which tests can replace.
fn sources() -> Sources<'static> {
    #[cfg(test)]
    if let Some(sources) = view_tests::OTHER_SOURCES.get() {
        return sources;
    }
    SOURCES.map(str::as_bytes)
}

/// Bytes from the operating system, which tests can see.
fn fresh<const N: usize>() -> [u8; N] {
    let bytes = tf_core::prg::os_random();
    #[cfg(test)]
    view_tests::DRAWN.with_borrow_mut(|drawn| drawn.push(bytes.to_vec()));
    bytes
}

const MALFORMED: Error = Error::Abort("malformed encoding");

fn encode(elements: &[Gf128]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(16 * elements.len());
    for i in 0..elements.len() {
        bytes.extend_from_slice(&elements[i].to_bytes());
    }
    bytes
}

/// Inverse of [`encode`].
fn decode(bytes: &[u8]) -> tf_net::Result<Vec<Gf128>> {
    if 16 * (bytes.len() / 16) != bytes.len() {
        return Err(MALFORMED);
    }
    let mut elements = Vec::with_capacity(bytes.len() / 16);
    for i in 0..bytes.len() / 16 {
        elements.push(Gf128::from_bytes(array(bytes, 16 * i)));
    }
    Ok(elements)
}

/// The `N` bytes of `bytes` from `start` on.
fn array<const N: usize>(bytes: &[u8], start: usize) -> [u8; N] {
    let mut array = [0; N];
    array.copy_from_slice(&bytes[start..start + N]);
    array
}

/// The members of `set`, in order.
fn members(set: PartySet) -> Vec<PartyId> {
    let mut members = Vec::with_capacity(set.len());
    for party in 0..32 {
        if set.contains(party) {
            members.push(party);
        }
    }
    members
}

/// The rows of an `N` by 128 matrix, which is wiped.
fn take_rows<const N: usize>(mut matrix: BitMatrix) -> [Gf128; N] {
    let mut elements = matrix.to_elements();
    let rows = elements[..].try_into().expect("N rows");
    ct::wipe(&mut elements);
    ct::wipe(matrix.words_mut());
    rows
}
