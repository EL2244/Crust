//! The oracles: each hash that the proof treats as a random oracle is one function here, with the fields of its input
//! in order and its answer decoded. SHA3-512 (hashes), cSHAKE256 (oracles) and keyed KMACXOF256 take a label
//! and encode_string parts (wire::Parts), so distinct lists of fields give distinct inputs. H and ExpandA are
//! FIPS 204's, on raw bytes. The generator's SHAKE128 joins its label, block and place raw, at fixed lengths.
use crate::wire::Parts;
use mldsa::sample::expand_a;
use mldsa::{Matrix, Set, Stream, Xof};
use zeroize::Zeroizing;

/// A hash, a commitment, or an identifier of 64 bytes.
pub type Digest = [u8; 64];

/// Fresh secret bytes, which a party takes once, at the start of a batch or of a resharing.
pub type Seed = [u8; 48];

/// A party's coin key, which turns the fresh bytes of a batch into all its later coins.
pub type Lasting = [u8; 32];

/// The labels of all inputs but the dealer's.
pub mod label {
    #![allow(missing_docs)]
    // Under SHA3-512.
    pub const KEY: &[u8] = b"graupel/key";
    pub const TABLE: &[u8] = b"graupel/table";
    pub const TABLE_PIECE: &[u8] = b"graupel/table-piece";
    pub const TASK: &[u8] = b"graupel/task";
    pub const SESSION: &[u8] = b"graupel/session";
    pub const BATCH: &[u8] = b"graupel/batch";
    pub const VIEW_BODIES: &[u8] = b"graupel/view-bodies";
    pub const OPENING_VIEW: &[u8] = b"graupel/opening-view";
    pub const VIEW_OPENERS: &[u8] = b"graupel/view-openers";
    pub const VIEW_VALUES: &[u8] = b"graupel/view-values";
    pub const CIPHERTEXT: &[u8] = b"graupel/ciphertext";
    pub const CIPHERTEXTS: &[u8] = b"graupel/ciphertexts";
    pub const CIPHERTEXT_HALF: &[u8] = b"graupel/ciphertext-half";
    pub const LOCK_CIPHERTEXTS: &[u8] = b"graupel/lock-ciphertexts";
    pub const REPORT: &[u8] = b"graupel/report";
    pub const STORED: &[u8] = b"graupel/stored";
    // Under cSHAKE256.
    pub const COMMIT_COIN: &[u8] = b"graupel/commit-coin";
    pub const COIN_PIECE: &[u8] = b"graupel/coin-piece";
    pub const COMMIT_W: &[u8] = b"graupel/commit-w";
    pub const HIDE_W: &[u8] = b"graupel/hide-w";
    pub const COIN: &[u8] = b"graupel/coin";
    pub const BLOCK: &[u8] = b"graupel/block";
    pub const UNIFORM_HALF: &[u8] = b"graupel/uniform-half";
    pub const LOCK: &[u8] = b"graupel/lock";
    pub const MASK_Z: &[u8] = b"graupel/mask-z";
    pub const VIEW_MASK: &[u8] = b"graupel/view-mask";
    // Under KMACXOF256.
    pub const DRAW: &[u8] = b"graupel/draw";
    pub const PAD_W: &[u8] = b"graupel/pad-w";
    pub const PAD_V: &[u8] = b"graupel/pad-v";
    pub const PAD_LOCK: &[u8] = b"graupel/pad-lock";
    pub const PAD_Z: &[u8] = b"graupel/pad-z";
    pub const VIEW_KEY: &[u8] = b"graupel/view-key";
    pub const MARK: &[u8] = b"graupel/mark";
    // The prefix of the generator's inputs.
    pub const GENERATOR: &[u8] = b"graupel/generator";
    // Under SHA3-512, for key generation and resharing.
    pub const COMMITTEE: &[u8] = b"graupel/committee";
}

/// The bits of a value below this modulus.
pub const fn width(modulus: u64) -> u32 {
    u64::BITS - (modulus - 1).leading_zeros()
}

/// The most tries for one value. A try is kept with chance over 1/2, so all fail with chance under 2^-256.
const TRIES: usize = 256;

/// A uniform value below a modulus, by rejection: each try reads whole bytes and keeps the low bits. After the last
/// try the value is 0. The count of refused tries shows in the time, and says nothing of the value that is kept.
fn one_below(stream: &mut Stream, modulus: u64) -> u64 {
    let bits = width(modulus);
    let (bytes, mask) = ((bits as usize + 7) / 8, u64::MAX >> (64 - bits));
    let (mut value, mut kept, mut tries) = (0, false, 0);
    while !kept && tries < TRIES {
        let mut word = [0u8; 8];
        stream.squeeze(&mut word[..bytes]);
        let x = u64::from_le_bytes(word) & mask;
        // How many tries are refused is public, and says nothing of the values that are kept.
        if ct::open(x < modulus) {
            (value, kept) = (x, true);
        }
        tries += 1;
    }
    value
}

/// This many uniform values below a modulus.
pub fn below(mut stream: Stream, count: usize, modulus: u64) -> Zeroizing<Vec<u64>> {
    let mut values = Zeroizing::new(Vec::with_capacity(count));
    for _ in 0..count {
        values.push(one_below(&mut stream, modulus));
    }
    values
}

/// SHA3-512 of the label, as a part, and the encoded parts.
fn sha3(label: &[u8], parts: &Parts) -> Digest {
    let mut sponge = Xof::sha3_512();
    sponge.absorb_string(label);
    sponge.with(parts.bytes()).digest64()
}

/// cSHAKE256 under the label.
fn cshake(label: &[u8], parts: &Parts) -> Stream {
    Xof::labelled(label).with(parts.bytes()).finish()
}

/// KMACXOF256 under a key and the label.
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

/// The hash of the ciphertexts that a value goes with, or 64 zero bytes where there are none.
fn source(source: Option<&Digest>) -> Digest {
    match source {
        Some(digest) => *digest,
        None => [0; 64],
    }
}

// Hashes.

/// The identifier of a key: the hash of its encoded public values.
pub fn key_id(encoded: &[u8]) -> Digest {
    sha3(label::KEY, &Parts::new().with(encoded))
}

/// The hash of a table's bytes: a hash of the hashes of its pieces of 2^20 bytes.
pub fn table(bytes: &[u8]) -> Digest {
    const PIECE: usize = 1 << 20;
    let (mut pieces, mut at) = (Vec::new(), 0);
    while at < bytes.len() {
        let end = if bytes.len() - at < PIECE { bytes.len() } else { at + PIECE };
        pieces.extend_from_slice(&sha3(label::TABLE_PIECE, &Parts::new().with(&bytes[at..end])));
        at = end;
    }
    sha3(label::TABLE, &Parts::new().with(&pieces))
}

/// The identifier of a task, from its bytes.
pub fn task(bytes: &[u8]) -> Digest {
    sha3(label::TASK, &Parts::new().with(bytes))
}

/// The session: the task, the signers with their commitments to the coin, and the coin.
pub fn session(task: &Digest, signers: &[u8], commitments: &[u8], coin: &Digest) -> Digest {
    sha3(label::SESSION, &Parts::new().with(task).with(signers).with(commitments).with(coin))
}

/// The batch's identifier: the session, and the digest of each block's ciphertexts.
pub fn batch(session: &Digest, blocks: &[Digest]) -> Digest {
    let mut parts = Parts::new();
    parts.part(session);
    for j in 0..blocks.len() {
        parts.part(&blocks[j]);
    }
    sha3(label::BATCH, &parts)
}

/// The view after the reply of the third round of preprocessing.
pub fn view_bodies(batch: &Digest, signers: &[u8], reply: &[u8]) -> Digest {
    sha3(label::VIEW_BODIES, &Parts::new().with(batch).with(signers).with(reply))
}

/// The view of a signing session: the view of the batch, the attempts and mu.
pub fn opening_view(view: &Digest, attempts: &[u8], mu: &[u8; 64]) -> Digest {
    sha3(label::OPENING_VIEW, &Parts::new().with(view).with(attempts).with(mu))
}

/// The view after the list of openers, which holds an entry for each of these attempts and signers.
pub fn view_openers(view: &Digest, attempts: &[u8], signers: &[u8], openers: &[u8]) -> Digest {
    sha3(label::VIEW_OPENERS, &Parts::new().with(view).with(attempts).with(signers).with(openers))
}

/// The view after the returned values of v, one for each of these attempts.
pub fn view_values(view: &Digest, attempts: &[u8], values: &[u8]) -> Digest {
    sha3(label::VIEW_VALUES, &Parts::new().with(view).with(attempts).with(values))
}

/// The hash of a key file's report.
pub fn report(report: &[u8]) -> Digest {
    sha3(label::REPORT, &Parts::new().with(report))
}

/// The hash of one half of a ciphertext, from its bytes by coefficient.
pub fn ciphertext_half(half: &[u8]) -> Digest {
    sha3(label::CIPHERTEXT_HALF, &Parts::new().with(half))
}

/// LockHash: the hash of the statistic's ciphertext and of the second halves of the five outputs of Switch, which the
/// lock's pad and both of the lock's draws take as their source.
pub fn lock_ciphertexts(statistic: &Digest, halves: &[Digest; 5]) -> Digest {
    let mut parts = Parts::new().with(statistic);
    for j in 0..5 {
        parts = parts.with(&halves[j]);
    }
    sha3(label::LOCK_CIPHERTEXTS, &parts)
}

/// The hash of a ciphertext, from the bytes of its two halves by coefficient.
pub fn ciphertext(c0: &[u8], c1: &[u8]) -> Digest {
    sha3(label::CIPHERTEXT, &Parts::new().with(c0).with(c1))
}

/// The digest of a block: the hashes of its ciphertexts, and the bytes of its noise bounds.
pub fn ciphertexts(hashes: &[u8], bounds: &[u8]) -> Digest {
    sha3(label::CIPHERTEXTS, &Parts::new().with(hashes).with(bounds))
}

// Oracles.

/// H of FIPS 204: the first 256 bytes of SHAKE256.
pub fn h(input: &[u8]) -> [u8; 256] {
    bytes(Xof::shake256().with(input).finish())
}

/// ExpandA of FIPS 204 for ML-DSA-65.
pub fn matrix(rho: &[u8; 32]) -> Matrix {
    expand_a(Set::MlDsa65, rho)
}

/// A party's commitment to its piece of the coin.
pub fn commit_coin(task: &Digest, party: u8, opener: &[u8]) -> Digest {
    bytes(cshake(label::COMMIT_COIN, &Parts::new().with(task).with(&number(party as usize)).with(opener)))
}

/// A party's piece of the coin, from the same input as its commitment.
pub fn coin_piece(task: &Digest, party: u8, opener: &[u8]) -> Digest {
    bytes(cshake(label::COIN_PIECE, &Parts::new().with(task).with(&number(party as usize)).with(opener)))
}

/// The joint coin: the task, the signers, all commitments and all pieces.
pub fn coin(task: &Digest, signers: &[u8], commitments: &[u8], pieces: &[u8]) -> Digest {
    bytes(cshake(label::COIN, &Parts::new().with(task).with(signers).with(commitments).with(pieces)))
}

/// The identifier of block j under a coin.
pub fn block_id(coin: &Digest, j: usize) -> [u8; 48] {
    bytes(cshake(label::BLOCK, &Parts::new().with(coin).with(&number(j))))
}

/// A party's commitment to its share of w in an attempt, and the 1,536 values below 2^14 that hide the share.
pub fn commit_w(batch: &Digest, attempt: usize, party: u8, opener: &[u8]) -> (Digest, Zeroizing<Vec<u64>>) {
    let input = Parts::new().with(batch).with(&number(attempt)).with(&number(party as usize)).with(opener);
    (bytes(cshake(label::COMMIT_W, &input)), below(cshake(label::HIDE_W, &input), 1_536, 1 << 14))
}

/// The half c1 of one limb of a row of the table: count values below the limb's prime.
pub fn uniform_half(
    seed: &[u8],
    kind: &[u8],
    number_of_row: usize,
    prime: u64,
    count: usize,
) -> Zeroizing<Vec<u64>> {
    let input =
        Parts::new().with(seed).with(kind).with(&number(number_of_row)).with(&(prime as u32).to_le_bytes());
    below(cshake(label::UNIFORM_HALF, &input), count, prime)
}

/// The coefficients of the lock's matrix k, below 769, with the digit of v' that it depends on if k < 4.
pub fn lock_matrix(
    batch: &Digest,
    attempt: usize,
    c_tilde: &[u8],
    k: usize,
    digit: Option<usize>,
    count: usize,
) -> Zeroizing<Vec<u64>> {
    let mut input = Parts::new().with(batch).with(&number(attempt)).with(c_tilde).with(&number(k));
    if let Some(digit) = digit {
        input.number(digit);
    }
    below(cshake(label::LOCK, &input), count, 769)
}

/// The 1,280 values that hide a party's share of z until the lock shows its unlock key.
pub fn mask_z(
    batch: &Digest,
    attempt: usize,
    party: u8,
    unlock_key: &[u8],
    modulus: u64,
) -> Zeroizing<Vec<u64>> {
    let input =
        Parts::new().with(batch).with(&number(attempt)).with(&number(party as usize)).with(unlock_key);
    below(cshake(label::MASK_Z, &input), 1_280, modulus)
}

/// The 48 bytes that hide a party's opener of one attempt under its key of the gate.
pub fn view_mask(view: &Digest, party: u8, key: &[u8], attempt: usize) -> [u8; 48] {
    bytes(cshake(
        label::VIEW_MASK,
        &Parts::new().with(view).with(&number(party as usize)).with(key).with(&number(attempt)),
    ))
}

/// The public vectors of a block: for each output, step and seed row, one stream of SHAKE128 on the generator's
/// label, the block's identifier and three bytes of place, read as 512 residues below 769 from two-byte words below
/// 85 times 769, the largest such multiple under 2^16.
pub fn streams(id: &[u8; 48], outputs: usize, steps: usize, rows: usize) -> Vec<u16> {
    let mut out = Vec::with_capacity(outputs * steps * rows * 512);
    for k in 0..outputs * steps * rows {
        let place = [(k / (steps * rows)) as u8, (k / rows % steps) as u8, (k % rows) as u8];
        out.extend_from_slice(&residues(id, &place));
    }
    out
}

/// The 512 residues of the stream at one place.
fn residues(id: &[u8; 48], place: &[u8; 3]) -> Vec<u16> {
    read_residues(Xof::shake128().with(label::GENERATOR).with(id).with(place).finish())
}

fn read_residues(mut stream: Stream) -> Vec<u16> {
    let mut out = Vec::with_capacity(512);
    for _ in 0..512usize {
        out.push(residue(&mut stream));
    }
    out
}

/// One residue below 769. After the last try it is 0.
fn residue(stream: &mut Stream) -> u16 {
    let (mut value, mut kept, mut tries) = (0, false, 0);
    while !kept && tries < TRIES {
        let word = stream.byte() as u16 | (stream.byte() as u16) << 8;
        if word < 85 * 769 {
            (value, kept) = (word % 769, true);
        }
        tries += 1;
    }
    value
}

// Pseudorandom functions.

/// The coins of one secret draw: length bytes under the party's coin key, on the party, the batch's fresh bytes, the
/// purpose, the attempt, the view so far and the hash of the ciphertexts that the draw goes with.
pub fn draw(
    coin_key: &[u8],
    party: u8,
    fresh: &[u8],
    purpose: &[u8],
    attempt: usize,
    view: &Digest,
    ciphertexts: Option<&Digest>,
    length: usize,
) -> Zeroizing<Vec<u8>> {
    let input = Parts::new()
        .with(&number(party as usize))
        .with(fresh)
        .with(purpose)
        .with(&number(attempt))
        .with(view)
        .with(&source(ciphertexts));
    let mut out = Zeroizing::new(vec![0; length]);
    kmac(coin_key, label::DRAW, &input).squeeze(&mut out);
    out
}

/// The pad of one pair of signers on one step: count values below the modulus under the pair's key, on the pair's
/// numbers, the lower first, the view, the attempt and the hash of the ciphertexts.
pub fn pad(
    pair_key: &[u8],
    step: &[u8],
    low: u8,
    high: u8,
    view: &Digest,
    attempt: usize,
    ciphertexts: Option<&Digest>,
    count: usize,
    modulus: u64,
) -> Zeroizing<Vec<u64>> {
    let input = Parts::new()
        .with(&number(low as usize))
        .with(&number(high as usize))
        .with(view)
        .with(&number(attempt))
        .with(&source(ciphertexts));
    below(kmac(pair_key, step, &input), count, modulus)
}

/// The value of the gate that a pair of signers owes to one of the two on a view.
pub fn view_key(pair_key: &[u8], low: u8, high: u8, view: &Digest, to: u8) -> [u8; 32] {
    let input = Parts::new()
        .with(&number(low as usize))
        .with(&number(high as usize))
        .with(view)
        .with(&number(to as usize));
    bytes(kmac(pair_key, label::VIEW_KEY, &input))
}

/// The value in a stored mark that only the holder of the coin key can form.
pub fn mark(coin_key: &[u8], key: &Digest, committee: &Digest, party: u8) -> [u8; 32] {
    bytes(kmac(coin_key, label::MARK, &Parts::new().with(key).with(committee).with(&number(party as usize))))
}

/// The hash whose first half ends a record at rest.
pub fn stored(record: &[u8]) -> Digest {
    sha3(label::STORED, &Parts::new().with(record))
}

/// The hash of a committee: its threshold, its size, its order, and each party's ML-KEM encapsulation key.
pub fn committee(threshold: u8, order: u64, keys: &[Vec<u8>]) -> Digest {
    let mut input = Parts::new();
    input.number(threshold as usize);
    input.number(keys.len());
    input.part(&order.to_le_bytes());
    for k in 0..keys.len() {
        input.part(&keys[k]);
    }
    sha3(label::COMMITTEE, &input)
}
