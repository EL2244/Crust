//! The plain format. The root signs the hash of the list, the key and the terms under a context that is reserved
//! for this purpose. Its parties approve a message under that context through an approver alone. The empty context
//! is reserved too, since a verifier may take the root's key as an X.509 anchor.
use mldsa::Set;
use nilas::certificate::{Certified, Terms};
use nilas::commit::digest_from;
use nilas::{Abort, PK_LEN, ext};

/// The context for keys of Nilas.
pub const CONTEXT: [u8; 22] = *b"nilas-root/certificate";
/// The context for keys of Flurry, which carry another guarantee.
pub const FLURRY: [u8; 17] = *b"nilas-root/flurry";
/// The context for range keys.
pub const RANGE_KEYS: [u8; 21] = *b"nilas-root/range-keys";
/// All contexts that start with these bytes are reserved.
pub const RESERVED: [u8; 11] = *b"nilas-root/";

/// Whether the context starts with [RESERVED].
pub fn reserved(ctx: &[u8]) -> bool {
    ctx.len() >= 11 && ctx[..11] == RESERVED[..]
}

/// The string for a key whose vouches passed. It reads in one way only.
pub fn string(key: &Certified) -> Vec<u8> {
    let mut out = key.list.to_vec();
    out.extend_from_slice(&key.pk);
    out.extend_from_slice(&key.terms.encode());
    out
}

/// What a verifier reads once for each key: the string and the root's signature on it.
pub fn credential(string: &[u8], signature: &[u8]) -> Vec<u8> {
    let mut out = string.to_vec();
    out.extend_from_slice(signature);
    out
}

/// Tests a credential for the kind of key that the context names. A context that is not reserved is refused, since the
/// root signs under it with no approver. So is the root's own key, under which each free signature of the root would
/// pass as a message. The root's key must come from the verifier's own settings. The result names no signer, and
/// verifies messages by [Certified::verify].
pub fn check_under(ctx: &[u8], set: Set, root: &[u8], credential: &[u8]) -> Result<Certified, Abort> {
    if !reserved(ctx) {
        return Err(Abort::Malformed);
    }
    let (terms, end) = Terms::decode(credential, 64 + PK_LEN)?;
    let pk = credential[64..64 + PK_LEN].to_vec();
    if *pk == *root {
        return Err(Abort::Malformed);
    }
    if !ext::verify(set, root, ctx, &credential[..end], &credential[end..]) {
        return Err(Abort::Vouch);
    }
    Ok(Certified { list: digest_from(credential, 0), signers: Vec::new(), pk, terms })
}

/// Tests a credential for a key of Nilas.
pub fn check(set: Set, root: &[u8], credential: &[u8]) -> Result<Certified, Abort> {
    check_under(&CONTEXT, set, root, credential)
}
