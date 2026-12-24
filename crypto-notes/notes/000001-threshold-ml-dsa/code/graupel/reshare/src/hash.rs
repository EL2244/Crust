//! The hashes, oracles and pseudorandom functions of resharing, in the forms of graupel::hash: SHA3-512, cSHAKE256
//! under the label, and KMACXOF256 under a key, each on encoded parts. A participant's number is an old signer's own
//! number, or 128 + i for new party i.
use graupel::hash::{Digest, below};
use graupel::key::Held;
use graupel::wire::Parts;
use mldsa::{Stream, Xof};
use zeroize::Zeroizing;

/// The labels of all inputs.
pub mod label {
    #![allow(missing_docs)]
    pub const RESHARE_TASK: &[u8] = b"graupel/reshare-task";
    pub const RESHARE_ID: &[u8] = b"graupel/reshare-id";
    pub const RESHARE_VIEW: &[u8] = b"graupel/reshare-view";
    pub const RESHARE_HANDLE: &[u8] = b"graupel/reshare-handle";
    pub const RESHARE_WEIGHTS: &[u8] = b"graupel/reshare-weights";
    pub const RESHARE_COIN_KEY: &[u8] = b"graupel/coin-key";
    pub const RECORD: &[u8] = b"graupel/record";
    pub const STORED: &[u8] = b"graupel/stored";
    pub const RESHARE_DRAW: &[u8] = b"graupel/reshare-draw";
    pub const PAIR: &[u8] = b"graupel/pair";
    pub const ECHO: &[u8] = b"graupel/echo";
    pub const RESHARE_POINT: &[u8] = b"graupel/reshare-point";
}

fn sha3(label: &[u8], parts: &Parts) -> Digest {
    let mut sponge = Xof::sha3_512();
    sponge.absorb_string(label);
    sponge.with(parts.bytes()).digest64()
}

fn cshake(label: &[u8], parts: &Parts) -> Stream {
    Xof::labelled(label).with(parts.bytes()).finish()
}

fn kmac(key: &[u8], label: &[u8], parts: &Parts) -> Stream {
    Xof::kmac256(key, label).with(parts.bytes()).finish_kmac_xof()
}

fn bytes<const N: usize>(mut stream: Stream) -> [u8; N] {
    let mut out = [0; N];
    stream.squeeze(&mut out);
    out
}

fn number(x: usize) -> [u8; 2] {
    (x as u16).to_le_bytes()
}

/// The hash of a committee.
pub fn committee(threshold: u8, order: u64, keys: &[Vec<u8>]) -> Digest {
    graupel::hash::committee(threshold, order, keys)
}

/// The identifier of a request to reshare, from its bytes.
pub fn reshare_task(bytes: &[u8]) -> Digest {
    sha3(label::RESHARE_TASK, &Parts::new().with(bytes))
}

/// The identifier of a resharing: the request, the old signers and all nonces.
pub fn reshare_id(task: &Digest, signers: &[u8], nonces: &[u8]) -> Digest {
    sha3(label::RESHARE_ID, &Parts::new().with(task).with(signers).with(nonces))
}

/// The view of the new parties once their fresh bytes are listed.
pub fn reshare_view(id: &Digest, fresh: &[u8]) -> Digest {
    sha3(label::RESHARE_VIEW, &Parts::new().with(id).with(fresh))
}

/// The handle of the new sharing: the view and all lists.
pub fn reshare_handle(view: &Digest, lists: &[u8]) -> Digest {
    sha3(label::RESHARE_HANDLE, &Parts::new().with(view).with(lists))
}

/// The bytes of the weights on which the new parties test their shares.
pub fn reshare_weights(id: &Digest, fresh: &[u8], length: usize) -> Vec<u8> {
    let mut out = vec![0; length];
    cshake(label::RESHARE_WEIGHTS, &Parts::new().with(id).with(fresh)).squeeze(&mut out);
    out
}

/// The pair key that a new share stores for a pair of new parties, from the key that the run formed.
#[inline(never)]
pub fn stored_pair_key(run_key: &[u8], id: &Digest, low: usize, high: usize) -> [u8; 32] {
    bytes(kmac(run_key, label::STORED, &Parts::new().with(id).with(&number(low)).with(&number(high))))
}

/// The hash of what a new party stores: its share, packed, and its stored pair keys in a row. The two parts go
/// straight into the sponge, since a buffer that grows would free a copy of the share.
#[inline(never)]
pub fn record(share: &[u8], pair_keys: &[u8]) -> Digest {
    let mut sponge = Xof::sha3_512();
    sponge.absorb_string(label::RECORD);
    sponge.absorb_string(share);
    sponge.absorb_string(pair_keys);
    sponge.digest64()
}

/// The coin key of a new party's share, under its secret for the committee, on the new handle and the record. So a
/// copy of a party that is led to store another share also gets other coins.
#[inline(never)]
pub fn reshare_coin_key(lasting: &[u8], handle: &Digest, record: &Digest) -> Held<32> {
    let mut out = Box::new(Zeroizing::new([0; 32]));
    kmac(lasting, label::RESHARE_COIN_KEY, &Parts::new().with(handle).with(record)).squeeze(&mut out[..]);
    out
}

/// The coins of one draw in a resharing, as draw gives a signer's.
pub fn reshare_draw(
    lasting: &[u8],
    number_in_run: usize,
    fresh: &[u8],
    purpose: &[u8],
    n: usize,
    view: &Digest,
    length: usize,
) -> Zeroizing<Vec<u8>> {
    let input =
        Parts::new().with(&number(number_in_run)).with(fresh).with(purpose).with(&number(n)).with(view);
    let mut out = Zeroizing::new(vec![0; length]);
    kmac(lasting, label::RESHARE_DRAW, &input).squeeze(&mut out);
    out
}

/// One half of a pair key from ML-KEM: under the secret of the capsule that a sent to b, on both numbers, the request
/// and both capsules, the lower number's first.
pub fn pair_key_part(secret: &[u8], a: usize, b: usize, task: &Digest, low: &[u8], high: &[u8]) -> [u8; 32] {
    bytes(kmac(
        secret,
        label::PAIR,
        &Parts::new().with(&number(a)).with(&number(b)).with(task).with(low).with(high),
    ))
}

/// The tag that the participant numbered from sends in its pair on a view, under the pair's key.
pub fn echo(
    pair_key: &[u8],
    id: &Digest,
    low: usize,
    high: usize,
    name: &[u8],
    from: usize,
    view: &Digest,
) -> [u8; 32] {
    bytes(kmac(
        pair_key,
        label::ECHO,
        &Parts::new()
            .with(id)
            .with(&number(low))
            .with(&number(high))
            .with(name)
            .with(&number(from))
            .with(view),
    ))
}

/// count values below a prime of Q, under the key of a pair of an old signer and a new party: a dealt point or the pad
/// on it, for the prime of this index.
pub fn reshare_point(
    pair_key: &[u8],
    id: &Digest,
    low: usize,
    high: usize,
    name: &[u8],
    prime_index: usize,
    count: usize,
    prime: u64,
) -> Zeroizing<Vec<u64>> {
    let input =
        Parts::new().with(id).with(&number(low)).with(&number(high)).with(name).with(&number(prime_index));
    below(kmac(pair_key, label::RESHARE_POINT, &input), count, prime)
}
