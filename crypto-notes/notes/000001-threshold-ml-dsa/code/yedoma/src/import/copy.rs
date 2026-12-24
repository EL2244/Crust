//! The owner's stored form of the secret key, and its test.
use super::checked;
use crate::Abort;
use crate::key::STACK;
use crate::profile::Profile;
use mldsa::Set::MlDsa65;
use seed_engine::hash;
use zeroize::Zeroizing;

/// An encoded secret key and its digest. The owner forms this once, when it makes or first takes the key, and no load
/// or restart calls it. If test_copy passes on the result, under a tr that was read apart from the key, the result
/// replaces each copy that has no digest, backups among them.
pub fn keep(sk: &[u8]) -> Zeroizing<Vec<u8>> {
    ct::wiped!(STACK, {
        let mut out = Zeroizing::new(Vec::with_capacity(sk.len() + 64));
        out.extend_from_slice(sk);
        hash::end("yedoma/kept", &mut out);
        out
    })
}

/// Step 1 of the import with no split, on the form that keep gave as read from the owner's store, and on the tr of the
/// owner's record. Malformed where split refuses the key, and Order on another tr or a profile that is not valid.
pub fn test_copy(profile: &Profile, kept: &[u8], tr: &[u8; 64]) -> Result<(), Abort> {
    ct::wiped!(4 * STACK, {
        if !profile.valid() {
            return Err(Abort::Order);
        }
        let Some(len) = hash::whole("yedoma/kept", kept) else { return Err(Abort::Malformed) };
        let sk = &kept[..len];
        if sk.len() != MlDsa65.sk_len() {
            return Err(Abort::Malformed);
        }
        let parts = mldsa::encode::sk_decode(MlDsa65, sk);
        let group = checked(profile, &[0; 64], &parts)?;
        if group.tr == *tr { Ok(()) } else { Err(Abort::Order) }
    })
}
