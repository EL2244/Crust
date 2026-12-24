//! The further hash functions: H and ExpandA of FIPS 204, cSHAKE256 under the labels of rows, descriptions and the rounds
//! of key generation, which the proof treats as random oracles, and the draw of a family of sets, whose rows rest on
//! counts over the family that SHAKE256 gives. Under a row, at most one part of an input (a body, a list of
//! entries) varies in length, but for the context and the message that H takes. Under draw the name and the last part
//! vary, and the names in use keep the inputs apart.
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::wipe::Wiped;
use mldsa::Matrix;
use mldsa::Set;
use mldsa::Xof;

pub(crate) mod bound;

/// H of FIPS 204 on a and then b, read to 64 bytes.
pub(crate) fn h(a: &[u8], b: &[u8]) -> Digest {
    Xof::shake256().with(a).with(b).digest64()
}

/// ExpandA, and whether its bytes sufficed. They run out with chance under 2^-256, and zeros then fill the rest.
pub(crate) fn matrix(rho: &[u8; 32]) -> (Matrix, bool) {
    mldsa::sample::try_expand_a(Set::MlDsa65, rho)
}

/// m sets of g parties from SHAKE256 on head: each takes the first g distinct parties b mod N + 1 of the stream of
/// bytes, reading only bytes b below 256 - 256 mod N.
pub(crate) fn sets(head: &[u8], n: u16, g: u16, m: usize) -> Vec<Parties> {
    let mut stream = Xof::shake256().with(head).finish();
    let g = usize::from(g);
    let top = 256 - 256 % u32::from(n);
    let mut out = Vec::with_capacity(m);
    for _ in 0..m {
        let (mut held, mut count) = (0u64, 0);
        while count < g {
            let b = u32::from(stream.byte());
            if b < top {
                let one = 1 << (b % u32::from(n));
                if held & one == 0 {
                    held |= one;
                    count += 1;
                }
            }
        }
        out.push(held);
    }
    out
}

/// The digest of a row's name and numbers.
pub(crate) fn row(numbers: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/row").with(numbers).digest64()
}

/// The digest of the enrolments that a dealer served, one after the other.
pub(crate) fn enrolments(all: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/enrolments").with(all).digest64()
}

/// The seal that ties party i's parcel to the whole record, under the shared key of the parcel.
pub(crate) fn record_tag(shared: &Key, i: Party, gid: &Digest) -> Key {
    Xof::labelled(b"rime-wider/record-tag").with(shared).with(&i.to_le_bytes()).with(gid).digest32()
}

/// The digest of a description. The label names the form of the rounds, so that builds on another form part at once.
pub(crate) fn description(description: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/description-for-pads").with(description).digest64()
}

/// What a party signs for its entry of round r: the round, its place and its body under the view so far (or, in round
/// 8, under the key's identifier).
pub(crate) fn entry(did: &Digest, over: &Digest, r: u8, j: Party, body: &[u8]) -> Digest {
    let x = Xof::labelled(b"rime-wider/entry").with(did).with(over).with(&[r]).with(&j.to_le_bytes());
    x.with(body).digest64()
}

/// The view after round r: the view before it and the entries of all parties.
pub(crate) fn view(view: &Digest, r: u8, entries: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/view").with(view).with(&[r]).with(entries).digest64()
}

/// The key of the pair i < j in one run, from the shared keys of the encapsulations by i and by j.
pub(crate) fn pair(did: &Digest, first: &Digest, i: Party, j: Party, by_i: &Key, by_j: &Key) -> Wiped<Key> {
    let x = Xof::labelled(b"rime-wider/pair").with(did).with(first);
    let x = x.with(&i.to_le_bytes()).with(&j.to_le_bytes()).with(by_i).with(by_j);
    let mut out = Wiped::new([0u8; 32]);
    x.finish().squeeze(&mut out.0[..]);
    out
}

/// The digest of the seed of the piece at a place of the family. It hashes the place, not the holder set, since a
/// family may list one set at two places.
pub(crate) fn seed_digest(did: &Digest, first: &Digest, place: usize, seed: &[u8]) -> Digest {
    let x = Xof::labelled(b"rime-wider/seed-digest").with(did).with(first);
    x.with(&(place as u64).to_le_bytes()).with(seed).digest64()
}

/// The salt and the seed of the matrix, from the coins of all parties.
pub(crate) fn salt(did: &Digest, first: &Digest, coins: &[u8]) -> (Digest, Key) {
    let mut stream = Xof::labelled(b"rime-wider/salt").with(did).with(first).with(coins).finish();
    let (mut salt, mut rho) = ([0u8; 64], [0u8; 32]);
    stream.squeeze(&mut salt);
    stream.squeeze(&mut rho);
    (salt, rho)
}

/// A value of a run that reads a digest. At the names in use, no input of hash::draw is the same.
pub(crate) fn draw_on(run: &Digest, name: &[u8], on: &Digest) -> Wiped<Key> {
    let mut out = Wiped::new([0u8; 32]);
    Xof::labelled(b"rime-wider/draw").with(run).with(name).with(on).finish().squeeze(&mut out.0[..]);
    out
}

/// The pad on a party's masked contributions, from the seed that its commitment binds.
pub(crate) fn contribution_pad(
    did: &Digest,
    view: &Digest,
    j: Party,
    sd: &[u8],
    len: usize,
) -> Wiped<Vec<u8>> {
    let x = Xof::labelled(b"rime-wider/contribution-pad").with(did).with(view).with(&j.to_le_bytes());
    let mut out = Wiped::new(vec![0; len]);
    x.with(sd).finish().squeeze(&mut out.0);
    out
}

/// The digest of a party's opening, which the record of key generation lists.
pub(crate) fn opening(opening: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/opening").with(opening).digest64()
}

/// The key's identifier, which every party signs in round 8.
pub(crate) fn key_identifier(did: &Digest, first: &Digest, rho: &Key, gid: &Digest) -> Digest {
    Xof::labelled(b"rime-wider/key-identifier").with(did).with(first).with(rho).with(gid).digest64()
}
