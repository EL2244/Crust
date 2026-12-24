//! Hashes of key generation as in rime-wider's labels.rs and under its labels, but for the label of did. The
//! proof treats them as random oracles, and each part of a hash but the last has a fixed length.
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::wipe::Wiped;
use mldsa::Xof;

/// did.
#[inline(never)]
pub(crate) fn description(b: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/description").with(b).digest64()
}
/// Signed: what party j signs in round r, under the view so far or, in round 8, the key's identifier.
#[inline(never)]
pub(crate) fn entry(did: &Digest, over: &Digest, r: u8, j: Party, body: &[u8]) -> Digest {
    let x = Xof::labelled(b"rime-wider/entry").with(did).with(over).with(&[r]).with(&j.to_le_bytes());
    x.with(body).digest64()
}
/// The view after round r.
#[inline(never)]
pub(crate) fn view(before: &Digest, r: u8, entries: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/view").with(before).with(&[r]).with(entries).digest64()
}
/// The key of the pair i < j in one run, from the shared keys of the encapsulations by i and by j.
#[inline(never)]
pub(crate) fn pair(did: &Digest, first: &Digest, i: Party, j: Party, low: &Key, high: &Key) -> Wiped<Key> {
    let x = Xof::labelled(b"rime-wider/pair").with(did).with(first).with(&i.to_le_bytes());
    let mut out = Wiped::new([0; 32]);
    x.with(&j.to_le_bytes()).with(low).with(high).finish().squeeze(&mut out.0[..]);
    out
}
/// The digest of the seed at a place.
#[inline(never)]
pub(crate) fn seed_digest(did: &Digest, first: &Digest, place: usize, seed: &[u8]) -> Digest {
    let x = Xof::labelled(b"rime-wider/seed-digest").with(did).with(first);
    x.with(&(place as u64).to_le_bytes()).with(seed).digest64()
}
/// The salt, then rho.
#[inline(never)]
pub(crate) fn salt(did: &Digest, first: &Digest, coins: &[u8]) -> [u8; 96] {
    let mut out = [0; 96];
    Xof::labelled(b"rime-wider/salt").with(did).with(first).with(coins).finish().squeeze(&mut out);
    out
}
/// The digest of an opening, which the record lists.
#[inline(never)]
pub(crate) fn opening(b: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/opening").with(b).digest64()
}
/// kid.
#[inline(never)]
pub(crate) fn key_identifier(did: &Digest, first: &Digest, rho: &[u8], gid: &Digest) -> Digest {
    Xof::labelled(b"rime-wider/key-identifier").with(did).with(first).with(rho).with(gid).digest64()
}
