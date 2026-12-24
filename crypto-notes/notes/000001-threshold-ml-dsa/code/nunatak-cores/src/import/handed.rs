//! The digest of a holder's vectors that goes beside its report.
use crate::key::GROUP_BYTES;
use crate::key::STACK;
use crate::key::Share;
use crate::key::vector_bytes;
use seed_engine::hash;
use seed_engine::hash::Digest;
use zeroize::Zeroizing;

fn of(kid: &[u8], j: u8, vectors: &[u8]) -> Zeroizing<Digest> {
    Zeroizing::new(hash::digest("nunatak-cores/handed", &[kid, &[j], vectors]))
}

/// The digest of kid, number and vectors of a share as read from the holder's store. It goes to the owner alone, on the
/// private link.
pub fn handed(share: &Share) -> Zeroizing<Digest> {
    ct::wiped!(STACK, {
        let mut vectors = Zeroizing::new(Vec::with_capacity(vector_bytes(&share.group.profile)));
        share.put_vectors(&mut vectors);
        of(&share.group.kid, share.me as u8, &vectors)
    })
}

/// The owner's test: whether its stored string ends with its digest, names the number j of the link, and gives the
/// digest that came on this link, compared in constant time.
pub fn matched(dealt: &[u8], j: usize, digest: &[u8]) -> bool {
    ct::wiped!(STACK, {
        let Some(len) = hash::whole("nunatak-cores/string", dealt) else { return false };
        if len < GROUP_BYTES + 65 {
            return false;
        }
        let number = ct::open(dealt[GROUP_BYTES]);
        let own = of(&dealt[68..132], number, &dealt[GROUP_BYTES + 65..len]);
        number as usize == j && hash::same(&own[..], digest)
    })
}
