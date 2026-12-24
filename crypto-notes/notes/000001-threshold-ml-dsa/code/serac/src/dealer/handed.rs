//! The digest of a holder's vectors that goes beside its report.
use super::kid;
use crate::key::GROUP_BYTES;
use crate::key::STACK;
use crate::key::Share;
use crate::key::vector_bytes;
use seed_engine::hash;
use seed_engine::hash::Digest;
use zeroize::Zeroizing;

fn of(kid: &Digest, j: u8, vectors: &[u8]) -> Zeroizing<Digest> {
    Zeroizing::new(hash::digest("serac/handed", &[kid, &[j], vectors]))
}

/// The digest of kid, number and vectors of a share as read from the holder's store. It goes to the dealer alone, on
/// the private link.
pub fn handed(share: &Share) -> Zeroizing<Digest> {
    ct::wiped!(STACK, {
        let mut vectors = Zeroizing::new(Vec::with_capacity(vector_bytes(&share.group.profile)));
        share.put_vectors(&mut vectors);
        of(&share.group.kid, share.me as u8, &vectors)
    })
}

/// The test of the dealer with this digest: whether its stored string ends with its digest, names the number j of the
/// link, and gives the digest that came on this link, compared in constant time.
pub fn matched(dealer: &Digest, dealt: &[u8], j: usize, digest: &[u8]) -> bool {
    ct::wiped!(STACK, {
        let Some(len) = hash::whole("serac/string", dealt) else { return false };
        let dealt = &dealt[..len];
        if len <= GROUP_BYTES {
            return false;
        }
        ct::open_slice(&dealt[..GROUP_BYTES + 1]);
        let number = dealt[GROUP_BYTES];
        let own = of(&kid(dealer, &dealt[..GROUP_BYTES]), number, &dealt[GROUP_BYTES + 1..]);
        number as usize == j && hash::same(&own[..], digest)
    })
}
