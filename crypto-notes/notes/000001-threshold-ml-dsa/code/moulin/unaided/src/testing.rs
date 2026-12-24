//! Committees, keys and shares on tapes, beside moulin-mpc's trusted dealer for tests of programs.
use moulin_core::secret::Secret;
pub use moulin_mpc::testing::*;

use crate::fips::{LEN_K, Matrix, PublicKey};
use crate::hash::Uniform;
use crate::share::{SHARE_P, SHARE_Q};
use crate::{Committee, GroupKey, Identity, Share};

/// The identities of the tapes "identity order i" for i from 1, and their committee under FIPS 204's key, with a label
/// of 32 bytes 7.
pub fn committee(t: u8, n: u8, order: u64) -> (Vec<Identity>, Committee) {
    let identities =
        Vec::from_iter((1..=n).map(|i| Identity::new(tape(&format!("identity {order} {i}")).bytes())));
    let keys = Vec::from_iter(identities.iter().map(|identity| identity.public_key().to_vec()));
    let committee = Committee::new(t, 0, &keys, [7; 32], order).unwrap();
    (identities, committee)
}

/// The key whose rho and t come from the tapes "rho" and "t".
pub fn key() -> PublicKey {
    PublicKey::new(Matrix::expand(&tape("rho").bytes()), tape("t").uniform(LEN_K).to_vec())
}

/// A share of that key with name 64 bytes 2 and CRS seed 64 bytes 3, on the tapes "sh", "sq" and "keys".
pub fn share_of(committee: &Committee, index: u8) -> Share {
    let public = GroupKey { committee: committee.hash(), name: [2; 64], key: key(), crs_seed: [3; 64] };
    let mut keys = Secret::new(vec![0; 32 * committee.size()]);
    tape("keys").fill(&mut keys);
    keys[32 * (index as usize - 1)..][..32].fill(0);
    let (mod_p, mod_q) = (tape("sh").uniform(SHARE_P), tape("sq").uniform(SHARE_Q));
    Share { public, committee: committee.clone(), index, mod_p, mod_q, keys }
}
