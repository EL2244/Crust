//! Protocol tests on a box without secrecy. The real backends are tested end to end in `tf-cli`.

mod keygen;
mod names;
pub(crate) mod prover;
#[path = "../../../tf-core/tests/support/remains.rs"]
pub(crate) mod remains;
mod reshare;
mod sizes;
mod store;
mod v3;

use crate::KeyShare;
use crate::potluck::{Order, Presignature};
use faest::{EM_128F, Scheme, SecretKey, Variant};
use tf_core::Prg;
use tf_net::{Error, Result};

pub(crate) const SCHEME: Scheme = Scheme { params: EM_128F, variant: Variant::Prime };

pub(crate) fn shares(threshold: usize, parties: usize) -> Vec<KeyShare> {
    crate::keygen::split(&SecretKey::generate(SCHEME), threshold, parties).unwrap()
}

pub(crate) fn whole_pool<'a>(presignature: &Presignature, message: &'a [u8]) -> Order<'a> {
    Order { sid: presignature.sid(), quorum: presignature.signers(), message }
}

pub(crate) fn is_refused<T>(result: &Result<T>) -> bool {
    matches!(result, Err(Error::Refused(_)))
}

pub(crate) fn failed_check<T>(result: &Result<T>) -> &'static str {
    match result {
        Err(Error::Abort(check)) => check,
        Err(error) => panic!("expected an abort, not {error}"),
        Ok(_) => panic!("expected an abort"),
    }
}

/// Damaged copies of `valid`: cut short, extended, or with one byte changed, often near the start.
pub(crate) fn mutations(valid: &[u8]) -> impl Iterator<Item = Vec<u8>> {
    let mut prg = Prg::new([7; 32]);
    (0..1000).map(move |case| {
        let mut bytes = valid.to_vec();
        let at = usize::from_le_bytes(prg.bytes()) % valid.len();
        let change = prg.bytes::<1>()[0].max(1);
        match case % 4 {
            0 => bytes.truncate(at),
            1 => bytes.resize(valid.len() + usize::from(change), change),
            2 => bytes[at] ^= change,
            _ => bytes[at % 80] ^= change,
        }
        bytes
    })
}
