//! The stored forms of the owner's two keys, and its test of the secret key.
use super::group_of;
use super::secret_key;
use crate::Abort;
use crate::key::STACK;
use crate::profile::Profile;
use mldsa::Set::MlDsa65;
use seed_engine::hash;
use zeroize::Zeroizing;

fn ended(label: &str, key: &[u8]) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(key.len() + 64));
    out.extend_from_slice(key);
    hash::end(label, &mut out);
    out
}

/// The stored form of an encoded secret key: the key and its digest. The owner forms it once, when the key enters its
/// store, and no load or restart calls it. Once test_copy has passed the result on the tr of a public key from another
/// source, it replaces each copy with no digest, backups among them.
pub fn keep(sk: &[u8]) -> Zeroizing<Vec<u8>> {
    ct::wiped!(STACK, { ended("nunatak-cores/owner-key", sk) })
}

/// The same for the secret key that authenticates the owner's links.
pub fn keep_link(key: &[u8]) -> Zeroizing<Vec<u8>> {
    ct::wiped!(STACK, { ended("nunatak-cores/link-key", key) })
}

/// The key of the links from its stored form. Malformed on another end.
pub fn read_link(kept: &[u8]) -> Result<&[u8], Abort> {
    ct::wiped!(STACK, {
        let Some(len) = hash::whole("nunatak-cores/link-key", kept) else { return Err(Abort::Malformed) };
        Ok(&kept[..len])
    })
}

/// Step 1 of the import with no split, on the stored form of the secret key as read from the owner's store, and on the
/// tr of the owner's record. Malformed where split refuses the key, and Order on another tr or a profile that is not
/// valid.
pub fn test_copy(profile: &Profile, kept: &[u8], tr: &[u8; 64]) -> Result<(), Abort> {
    ct::wiped!(4 * STACK, {
        if !profile.valid() {
            return Err(Abort::Order);
        }
        let parts = mldsa::encode::sk_decode(MlDsa65, secret_key(kept)?);
        let group = group_of(profile, &[0; 64], &parts)?;
        if group.tr == *tr { Ok(()) } else { Err(Abort::Order) }
    })
}
