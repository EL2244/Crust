//! A holder's test of a string that comes again.
use super::kid;
use crate::key::GROUP_BYTES;
use crate::key::STACK;
use crate::key::Share;
use crate::key::vector_bytes;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use zeroize::Zeroizing;

/// The test of section 2 after take has given Used: whether the string ends with its digest and gives the kid of the
/// stored share under the dealer of the link, this share fits these keys, and the string holds its number and vectors,
/// compared in constant time.
pub fn holds(dealer: &Digest, share: &Share, keys: &Keys, dealt: &[u8]) -> bool {
    ct::wiped!(STACK, {
        let Some(len) = hash::whole("serac/string", dealt) else { return false };
        let dealt = &dealt[..len];
        if len <= GROUP_BYTES {
            return false;
        }
        ct::open_slice(&dealt[..GROUP_BYTES]);
        if kid(dealer, &dealt[..GROUP_BYTES]) != share.group.kid || !share.fits(keys) {
            return false;
        }
        let mut own = Zeroizing::new(Vec::with_capacity(1 + vector_bytes(&share.group.profile)));
        own.push(share.me as u8);
        share.put_vectors(&mut own);
        hash::same(&own, &dealt[GROUP_BYTES..])
    })
}
