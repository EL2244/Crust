//! A holder's test of a string that comes again.
use crate::key::GROUP_BYTES;
use crate::key::STACK;
use crate::key::Share;
use crate::key::vector_bytes;
use seed_engine::hash;
use seed_engine::keys::Keys;
use zeroize::Zeroizing;

/// The test of step 4 of the import after take has given Used, on the keys and the string that take got: whether the
/// string ends with its digest, the stored share fits these keys, and the string holds the group, number and vectors
/// of this share, compared in constant time. Name and owner are left to take.
pub fn holds(share: &Share, keys: &Keys, dealt: &[u8]) -> bool {
    ct::wiped!(STACK, {
        let Some(len) = hash::whole("nunatak-cores/string", dealt) else { return false };
        if len < GROUP_BYTES + 65 {
            return false;
        }
        let mut own =
            Zeroizing::new(Vec::with_capacity(GROUP_BYTES + 65 + vector_bytes(&share.group.profile)));
        own.extend_from_slice(&share.group.encode());
        own.push(share.me as u8);
        own.extend_from_slice(&dealt[GROUP_BYTES + 1..GROUP_BYTES + 65]);
        share.put_vectors(&mut own);
        share.fits(keys) && hash::same(&own, &dealt[..len])
    })
}
