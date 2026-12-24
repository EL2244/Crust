//! A dealt key for tests.
use super::record::Record;
use mldsa::Set::MlDsa65;
use nunatak_cores::Abort;
use nunatak_cores::import::{keep, split, take};
use nunatak_cores::key::Share;
use nunatak_cores::profile::Profile;
use seed_engine::keys::{Keys, Terms};

/// ML-DSA.KeyGen on a seed, its split for the set-up that all holders report, and each holder's share. All holders take
/// their fresh bytes from the dealer's.
pub fn deal(
    p: &Profile,
    (keys, record): (&[Keys], &Record),
    seed: &[u8; 32],
    fresh: &[u8; 64],
) -> Result<Vec<Share>, Abort> {
    let (terms, name) = record.reported(keys).ok_or(Abort::Order)?;
    deal_on(p, (&terms, &name), (keys, record), seed, fresh)
}

/// The same on terms and a name that the owner has taken, reported or not.
pub fn deal_on(
    p: &Profile,
    (terms, name): (&Terms, &[u8; 64]),
    (keys, record): (&[Keys], &Record),
    seed: &[u8; 32],
    fresh: &[u8; 64],
) -> Result<Vec<Share>, Abort> {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], zeroize::Zeroizing::new(vec![0; MlDsa65.sk_len()]));
    assert!(mldsa::keygen(MlDsa65, seed, &mut pk, &mut sk));
    let dealt = split(p, terms, (&record.kems, &[9; 64], name), &keep(&sk), fresh)?;
    let one = |(k, b): (&Keys, &zeroize::Zeroizing<Vec<u8>>)| {
        take(p, (&[9; 64], &[]), record.with(k), &pk, b, fresh.first_chunk().unwrap())
    };
    keys.iter().zip(&dealt).map(one).collect()
}
