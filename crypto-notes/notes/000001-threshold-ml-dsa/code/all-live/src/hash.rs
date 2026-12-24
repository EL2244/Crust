//! The functions that the proof treats as random oracles: H, ExpandA and ExpandS of FIPS 204, and cSHAKE256 under each
//! label. The row fixes the length of each part but context and message under H, so parts need no frame.
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::wipe::Wiped;
use gauss::Block;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::Set;
use mldsa::Xof;

fn read(x: Xof, len: usize) -> Wiped<Vec<u8>> {
    let mut out = Wiped::new(vec![0; len]);
    x.finish().squeeze(&mut out.0);
    out
}

fn read_blocks(x: Xof, count: usize) -> Wiped<Vec<Block>> {
    let mut out = Wiped::new(vec![[0; 136]; count]);
    let mut stream = x.finish();
    for m in 0..count {
        stream.squeeze(&mut out.0[m]);
    }
    out
}

/// H of FIPS 204 on a and then b: the first 256 bytes of SHAKE256.
pub(crate) fn h(a: &[u8], b: &[u8]) -> [u8; 256] {
    let mut out = [0; 256];
    Xof::shake256().with(a).with(b).finish().squeeze(&mut out);
    out
}

/// ExpandA. Its bytes run out with chance under 2^-256, and zeros then fill the rest.
pub(crate) fn matrix(rho: &[u8; 32]) -> Matrix {
    mldsa::sample::expand_a(Set::MlDsa65, rho)
}

/// ExpandS, into 5 and 6 polynomials mod q. Its bytes run out with chance under 2^-253. Its values then stand, and the
/// test of the piece judges them like any other draw.
pub(crate) fn secret(seed: &[u8; 64], one: &mut [Poly], two: &mut [Poly]) {
    let _ = mldsa::sample::expand_s(Set::MlDsa65, seed, one, two);
}

/// The secret from which one deal draws: the dealer's bytes under the row and all encapsulation keys.
pub(crate) fn dealing(seed: &[u8; 64], row: &[u8; 3], keys: &[Vec<u8>]) -> Wiped<Digest> {
    let mut x = Xof::labelled(b"all-live/dealing").with(seed).with(row);
    for j in 0..keys.len() {
        x.absorb(&keys[j]);
    }
    let mut out = Wiped::new([0; 64]);
    x.finish().squeeze(&mut out.0[..]);
    out
}

/// The dealer's randomness for one purpose, party and draw.
pub(crate) fn deal(seed: &[u8; 64], purpose: u8, party: Party, draw: u16, len: usize) -> Wiped<Vec<u8>> {
    let x = Xof::labelled(b"all-live/deal").with(seed).with(&[purpose]);
    read(x.with(&party.to_le_bytes()).with(&draw.to_le_bytes()), len)
}

/// The pad that hides a parcel, from the shared key of its ciphertext.
pub(crate) fn parcel_pad(shared: &Key, len: usize) -> Wiped<Vec<u8>> {
    read(Xof::labelled(b"all-live/parcel-pad").with(shared), len)
}

/// The tag that binds the hidden part of a parcel to its party and to the head of the record.
pub(crate) fn parcel_tag(shared: &Key, party: Party, head: &[u8], hidden: &[u8]) -> Key {
    Xof::labelled(b"all-live/parcel-tag")
        .with(shared)
        .with(&party.to_le_bytes())
        .with(head)
        .with(hidden)
        .digest32()
}

/// The digest of a parcel, which the group record lists.
pub(crate) fn parcel_digest(parcel: &[u8]) -> Key {
    Xof::labelled(b"all-live/parcel").with(parcel).digest32()
}

/// The name of a group.
pub(crate) fn group(record: &[u8]) -> Digest {
    Xof::labelled(b"all-live/group").with(record).digest64()
}

/// The secret from which one session of a party draws, from its lasting key and fresh bytes.
pub(crate) fn token(gid: &Digest, party: Party, key: &Key, fresh: &[u8; 48]) -> Wiped<Digest> {
    let x = Xof::labelled(b"all-live/token").with(gid).with(&party.to_le_bytes()).with(key).with(fresh);
    let mut out = Wiped::new([0; 64]);
    x.finish().squeeze(&mut out.0[..]);
    out
}

/// The random blocks of the nonce of attempt k.
pub(crate) fn nonce(token: &Digest, k: u16, count: usize) -> Wiped<Vec<Block>> {
    read_blocks(Xof::labelled(b"all-live/nonce").with(token).with(&k.to_le_bytes()), count)
}

/// The seed of the pads that hide a party's commitments.
pub(crate) fn seed(token: &Digest) -> Wiped<[u8; 48]> {
    let mut out = Wiped::new([0; 48]);
    Xof::labelled(b"all-live/seed").with(token).finish().squeeze(&mut out.0[..]);
    out
}

/// The digest that binds a party to its seed.
pub(crate) fn commit(gid: &Digest, party: Party, seed: &[u8]) -> Digest {
    Xof::labelled(b"all-live/commit").with(gid).with(&party.to_le_bytes()).with(seed).digest64()
}

/// The pad of len bytes that hides the commitments of attempt k.
pub(crate) fn commit_pad(gid: &Digest, party: Party, seed: &[u8], k: u16, len: usize) -> Wiped<Vec<u8>> {
    read(
        Xof::labelled(b"all-live/commit-pad")
            .with(gid)
            .with(&party.to_le_bytes())
            .with(seed)
            .with(&k.to_le_bytes()),
        len,
    )
}

/// The name of a session: all that the parties bound before a seed was opened.
pub(crate) fn session(gid: &Digest, mu: &Digest, digests: &[u8], sum: &[u8]) -> Digest {
    Xof::labelled(b"all-live/session").with(gid).with(mu).with(digests).with(sum).digest64()
}

/// The label of pads, coins and masks: the session and the commitment hashes of its attempts.
pub(crate) fn label(session: &Digest, hashes: &[u8]) -> Digest {
    Xof::labelled(b"all-live/label").with(session).with(hashes).digest64()
}

/// The random blocks of one draw of pads for the scores.
pub(crate) fn pad(token: &Digest, label: &Digest, draw: u16, count: usize) -> Wiped<Vec<Block>> {
    read_blocks(Xof::labelled(b"all-live/score-pad").with(token).with(label).with(&draw.to_le_bytes()), count)
}

/// The coins of the tests, eight bytes an attempt.
pub(crate) fn coins(token: &Digest, label: &Digest, len: usize) -> Wiped<Vec<u8>> {
    read(Xof::labelled(b"all-live/coin").with(token).with(label), len)
}

/// The bytes of the mask of a pair for attempt k.
pub(crate) fn mask(pair: &[u8], label: &Digest, k: u16, len: usize) -> Wiped<Vec<u8>> {
    read(Xof::labelled(b"all-live/mask").with(pair).with(label).with(&k.to_le_bytes()), len)
}
