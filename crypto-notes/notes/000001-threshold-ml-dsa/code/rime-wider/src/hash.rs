//! The hash functions that the proof treats as random oracles, each cSHAKE256 under a label of its own. Parts have no frame: under a row, at most one part of an input
//! (a name, a list of seeds, a parcel) varies in length. Under draw the name and the last part vary, and the names in use keep the inputs apart.
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::wipe::Wiped;
use gauss::Block;
use mldsa::Xof;

fn read(x: Xof, len: usize) -> Wiped<Vec<u8>> {
    let mut out = Wiped::new(vec![0; len]);
    x.finish().squeeze(&mut out.0);
    out
}

/// count blocks of 136 bytes.
pub(crate) fn blocks(x: Xof, count: usize) -> Wiped<Vec<Block>> {
    let mut out = Wiped::new(vec![[0; 136]; count]);
    let mut stream = x.finish();
    for m in 0..count {
        stream.squeeze(&mut out.0[m]);
    }
    out
}

/// The key of all of a dealer's streams: its 64 fresh bytes under the row's digest and the digest of the enrolments.
pub(crate) fn deal_key(seed: &[u8; 64], row: &Digest, origin: &Digest) -> Wiped<[u8; 64]> {
    let mut out = Wiped::new([0u8; 64]);
    Xof::labelled(b"rime-wider/deal-key").with(seed).with(row).with(origin).finish().squeeze(&mut out.0[..]);
    out
}

/// A stream of the dealer's, under its key (deal_key), for one purpose and index.
pub(crate) fn deal(seed: &[u8; 64], purpose: u8, index: u64, len: usize) -> Wiped<Vec<u8>> {
    read(Xof::labelled(b"rime-wider/deal").with(seed).with(&[purpose]).with(&index.to_le_bytes()), len)
}

/// The pad that hides a parcel, from the shared key of its ciphertext.
pub(crate) fn parcel_pad(shared: &Key, len: usize) -> Wiped<Vec<u8>> {
    read(Xof::labelled(b"rime-wider/parcel-pad").with(shared), len)
}

/// The digest of a parcel, which the group record lists.
pub(crate) fn parcel_digest(parcel: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/parcel").with(parcel).digest64()
}

/// The tag that closes the seeds of party i inside its parcel, under the digest of the record's head, so that a party
/// can tell a parcel that does not open or that belongs to another key.
pub(crate) fn seeds_tag(head: &Digest, party: Party, seeds: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/seeds").with(head).with(&party.to_le_bytes()).with(seeds).digest64()
}

/// The digest of a record up to its per-party digests.
pub(crate) fn head(record: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/head").with(record).digest64()
}

/// The name of a group.
pub(crate) fn group(record: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/group").with(record).digest64()
}

/// The random blocks of the piece at a place of the family, from its seed and the salt of the run.
pub(crate) fn piece(seed: &[u8], salt: &Digest, place: usize, count: usize) -> Wiped<Vec<Block>> {
    blocks(
        Xof::labelled(b"rime-wider/piece").with(seed).with(salt).with(&(place as u64).to_le_bytes()),
        count,
    )
}

/// The key of a group of parties: a hash of the seeds of all pieces that every member holds, in the order of the
/// family. All members derive it; nobody else can.
pub(crate) fn group_key(g: Parties, seeds: &[u8]) -> Wiped<Key> {
    let x = Xof::labelled(b"rime-wider/group-key").with(&g.to_le_bytes()).with(seeds);
    let mut out = Wiped::new([0; 32]);
    x.finish().squeeze(&mut out.0[..]);
    out
}

/// The random blocks of a group's noise, under its key, the salt of the run, which is fixed only once all seeds are
/// bound, and the group's place in the family, so that a group that the family draws twice has two noises.
pub(crate) fn noise(key: &Key, salt: &Digest, place: u64, count: usize) -> Wiped<Vec<Block>> {
    blocks(Xof::labelled(b"rime-wider/noise").with(key).with(salt).with(&place.to_le_bytes()), count)
}

/// The secret from which one session of a party draws, from its lasting key and fresh bytes.
pub(crate) fn token(gid: &Digest, party: Party, key: &Key, fresh: &[u8; 48]) -> Wiped<Digest> {
    let x = Xof::labelled(b"rime-wider/token").with(gid).with(&party.to_le_bytes()).with(key).with(fresh);
    let mut out = Wiped::new([0; 64]);
    x.finish().squeeze(&mut out.0[..]);
    out
}

/// The random blocks of the nonce of attempt k.
pub(crate) fn nonce(token: &Digest, k: u16, count: usize) -> Wiped<Vec<Block>> {
    blocks(Xof::labelled(b"rime-wider/nonce").with(token).with(&k.to_le_bytes()), count)
}

/// The seed of the pads that hide a party's commitments.
pub(crate) fn seed(token: &Digest) -> Wiped<[u8; 48]> {
    let mut out = Wiped::new([0; 48]);
    Xof::labelled(b"rime-wider/seed").with(token).finish().squeeze(&mut out.0[..]);
    out
}

/// The digest that binds a party to its seed.
pub(crate) fn commit(gid: &Digest, party: Party, seed: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/commit").with(gid).with(&party.to_le_bytes()).with(seed).digest64()
}

/// The pads of len bytes that hide the commitments of attempts first to first + count - 1, one after the other.
pub(crate) fn commit_pad(
    gid: &Digest,
    party: Party,
    seed: &[u8],
    first: usize,
    count: usize,
    len: usize,
) -> Wiped<Vec<u8>> {
    let head = Xof::labelled(b"rime-wider/commit-pad").with(gid).with(&party.to_le_bytes()).with(seed);
    let mut out = Wiped::new(vec![0; count * len]);
    for m in 0..count {
        let x = head.clone().with(&((first + m) as u16).to_le_bytes());
        x.finish().squeeze(&mut out.0[m * len..(m + 1) * len]);
    }
    out
}

/// The name of a session: the signer set and all that its members bound before a seed was opened.
pub(crate) fn session(gid: &Digest, mu: &Digest, signers: Parties, digests: &[u8], sum: &[u8]) -> Digest {
    let x = Xof::labelled(b"rime-wider/session").with(gid).with(mu).with(&signers.to_le_bytes());
    x.with(digests).with(sum).digest64()
}

/// The label of pads, coins and masks: the session and the commitment hashes of its attempts.
pub(crate) fn label(session: &Digest, hashes: &[u8]) -> Digest {
    Xof::labelled(b"rime-wider/label").with(session).with(hashes).digest64()
}

/// The random blocks of one draw of pads for the scores.
pub(crate) fn pad(token: &Digest, label: &Digest, draw: u16, count: usize) -> Wiped<Vec<Block>> {
    blocks(Xof::labelled(b"rime-wider/score-pad").with(token).with(label).with(&draw.to_le_bytes()), count)
}

/// The coins of the tests: eight bytes an attempt with a matched table, and 512 with Rime's own test.
pub(crate) fn coins(token: &Digest, label: &Digest, len: usize) -> Wiped<Vec<u8>> {
    read(Xof::labelled(b"rime-wider/coin").with(token).with(label), len)
}

/// The bytes of the mask of a pair for attempt k.
pub(crate) fn mask(pair: &[u8], label: &Digest, k: u16, len: usize) -> Wiped<Vec<u8>> {
    read(Xof::labelled(b"rime-wider/mask").with(pair).with(label).with(&k.to_le_bytes()), len)
}

/// The lasting key of a party, from all the seeds that it holds.
pub(crate) fn own_key(party: Party, seeds: &[u8]) -> Wiped<Key> {
    let x = Xof::labelled(b"rime-wider/own-key").with(&party.to_le_bytes()).with(seeds);
    let mut out = Wiped::new([0; 32]);
    x.finish().squeeze(&mut out.0[..]);
    out
}

/// A 32-byte seed for one use of a party's lasting seed.
pub(crate) fn sub_seed(seed: &[u8; 64], label: &[u8]) -> Wiped<Key> {
    let mut out = Wiped::new([0; 32]);
    Xof::labelled(b"rime-wider/sub-seed").with(seed).with(label).finish().squeeze(&mut out.0[..]);
    out
}

/// A 64-byte seed for one use of a party's lasting seed, under a label of its own, so that no 32-byte sub-seed is a
/// prefix of it.
pub(crate) fn sub_seed64(seed: &[u8; 64], label: &[u8]) -> Wiped<[u8; 64]> {
    let mut out = Wiped::new([0; 64]);
    Xof::labelled(b"rime-wider/sub-seed-64").with(seed).with(label).finish().squeeze(&mut out.0[..]);
    out
}

/// The secret of one run of key generation, from the party's seed, the description and 32 fresh bytes.
pub(crate) fn run(seed: &[u8; 64], did: &Digest, fresh: &Key) -> Wiped<Digest> {
    let mut out = Wiped::new([0; 64]);
    Xof::labelled(b"rime-wider/run").with(seed).with(did).with(fresh).finish().squeeze(&mut out.0[..]);
    out
}

/// A value of a run: its name, a number and its length.
pub(crate) fn draw(run: &Digest, name: &[u8], x: u64, len: usize) -> Wiped<Vec<u8>> {
    read(Xof::labelled(b"rime-wider/draw").with(run).with(name).with(&x.to_le_bytes()), len)
}

/// The commitment to a party's coin, which names the party and its run by the encapsulations sent beside it.
pub(crate) fn coin_commitment(did: &Digest, party: Party, cts: &[u8], coin: &[u8]) -> Digest {
    let x = Xof::labelled(b"rime-wider/coin-commitment").with(did).with(&party.to_le_bytes());
    x.with(cts).with(coin).digest64()
}

/// The commitment of round 5, under the view after round 4, to a pad's seed or, with no pad, the opening.
pub(crate) fn contribution(did: &Digest, view: &Digest, party: Party, opening: &[u8]) -> Digest {
    let x = Xof::labelled(b"rime-wider/contribution").with(did).with(view).with(&party.to_le_bytes());
    x.with(opening).digest64()
}

/// The bytes of the masks of a pair in key generation, a use that signing never makes.
pub(crate) fn keygen_mask(key: &Key, salt: &Digest, len: usize) -> Wiped<Vec<u8>> {
    read(Xof::labelled(b"rime-wider/keygen-mask").with(key).with(salt), len)
}

/// The pad that seals the seed of the piece at a place of the family under a pair key, in key generation. It hashes the
/// place, not the holder set, since a family may list one set at two places.
pub(crate) fn seal(pair: &Key, place: usize) -> Wiped<Key> {
    let mut out = Wiped::new([0u8; 32]);
    let x = Xof::labelled(b"rime-wider/seal").with(pair).with(&(place as u64).to_le_bytes());
    x.finish().squeeze(&mut out.0[..]);
    out
}
