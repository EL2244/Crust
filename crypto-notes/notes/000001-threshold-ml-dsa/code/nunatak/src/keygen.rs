//! Key generation with no trusted party, and the import of a stock key by a dealer's split. Both end in the same
//! [Share].
//!
//! Piece i of s and pair key K_i belong to the two parties other than i, and seed i is the stream
//! F(K_i; sid, label, number) of [hash::stream]. In a run of generation with roles (D, E1, E2), piece A is the one
//! that E2 lacks, B the one that E1 lacks and C the one that D lacks.
//!
//! Generation. Each pair agrees on a shared secret by ML-KEM-1024, in messages bound to the run (below), and keeps
//! [pair_key] of that secret and sid as its pair key, so a copy of a party that
//! reaches another session holds another pair key on every link. Each coefficient of s is 3x + x' - 4 for two digits x, x' in Z_3, and each digit is
//! x_A + x_B + x_C mod 3, one part from each seed. D deals the bits [a = 1] and [a = 2] of a = x_A + x_B as sums
//! o^(1) + o^(2) over Z_q, o^(1) from seed A and o^(2) sent to E2. E1 and E2 each send one value a coefficient,
//! d_1 and d_2, from which both put s_C = d_1 + d_2 + 3 l_0 + l'_0 - 4. Each message is a relation of degree two
//! between the other two parties, and three distributed proofs over Fq11 (proof.rs) check them, with coins by
//! Fiat-Shamir: the prover hashes sid with the statement, and sid with each level, under a salt that it shares with
//! its second verifier, the first verifier takes the chain of digests from the prover, and the two verifiers swap
//! their final values and last coin, and both test. Each coin after the first reads the coins before it. The MAC of
//! each swap reads the proof's chain, so the two verifiers compare their whole chains. E2's proof reads nothing that
//! E1 sends. Then each party gets the piece of rho that it lacks, and then the piece of t_J = A s1_J + s2_J, as a
//! value from one holder and a keyed hash from the other. A signer opens its pieces of
//! rho only once all its tests have passed, and D opens nothing until it holds both signers' openings, which are
//! their word that the check passed. Last, both holders of each piece send the party that lacks it a seal of the
//! piece (a digest of 64 bytes under a salt from the piece's pair key, [seal]), which that party compares and keeps
//! for a repair; and each pair echoes a digest of 64 bytes under their pair key on sid, rho, t and the piece that
//! both hold. A party keeps nothing unless both echoes and both seals agree.
//!
//! Import. A dealer that holds a stock key splits s1 and s2 into three pieces, uniform mod q, that sum to the key,
//! and gives each party pk, t0 and its two pieces, closed by a digest ([split]); the caller carries these on private
//! links that are authenticated at both ends (the specification's duties of the caller). A party tests the digest
//! first, since an opening of t on damaged bytes would show the damaged part. The parties then agree on pair keys, open
//! the pieces of t as above and refuse unless their sum gives the dealer's pk and t0, and seal and echo as above.
//! These checks show that A s1 + s2 of the pieces' sum gives pk's t, not that the sum is short: the parties take that
//! on the dealer's word.
//!
//! Seeds and nonces. A party starts as a [Listed], on the three identity keys of its run. Its own seed is [own_seed]:
//! the caller's fresh seed, the roles, its number and these keys, hashed under a lasting secret of the party's
//! identity that the caller gives. So a fresh seed that repeats on another list gives other draws, and round 1 takes
//! the list that the seed read. Its nonce n_i is [hash::hedge] of its own seed, the caller's clock and a key from that
//! seed, so a party started again from a seed that was used before, at a later clock, names a new session.
//!
//! The run. Rounds 0 and 1 have no pair key yet, so the caller's authentication binds them. Round 1 is
//! [Listed::bind]: the party hashes the roles, the three identity keys, its own message of round 0 and the two that
//! it took (run_digest), and its reply is a head with this digest, then its ciphertexts. The caller authenticates
//! that reply whole. Round 2 is [Bound::checked], which takes the two replies that the caller has checked, refuses
//! them unless their heads hold the party's own digest, and reads the ciphertexts from them alone. The digest reads
//! the receiver's new nonce, so a message of an earlier run fails, and round 0 needs no authentication of its own.
//!
//! Messages. A party's reply in a round is its messages to the other two, in increasing order of party, each of
//! the length that [length] gives; in rounds 0 and 1 it is one message to both (its nonce and encapsulation keys,
//! then its ciphertexts, which go behind the head of [HEAD] bytes), and sid hashes all six, without the heads, so
//! every pair key enters every stream. After each round but round 1, [relay] turns the three
//! replies into each party's input for the next round: the round's number (one byte), then the messages to it from
//! the others in increasing order of party. The input of round 0 is empty, and round 2 takes two replies and no
//! number. Each other round refuses an input that names another round (Order). From step 2 on, each message that is not empty goes as (body xor pad) and a tag: the tag
//! is a MAC of the body under a key of one use from the seed of its two ends and its place, and the pad is the
//! stream of that seed for the place under the name SHA3-512(sid, tag). A signer's MAC and the salt of its proof
//! also read its digest of the dealing, which its first body to the other signer carries, and the MAC of a message
//! that carries a final reads that proof's chain. So a third party that runs the network can neither read nor change
//! a message, and no pad covers two different bodies, even from two copies of a party's state. In particular
//! E1 and E2 check a MAC under seed C on every message between them (d_1, d_2, the proofs' levels and
//! the swaps) before either opens anything. Without the MACs a corrupt D that runs the network could rewrite the
//! swap between E1 and E2, whose plaintexts it knows as the prover, and pass a false dealing.
//!
//! Steps of generation: 0 nonces and encapsulation keys; 1 heads and ciphertexts; 2 D's dealt values and E1's d_1,
//! each with its proof; 3 E2's d_2 with its proof, and the first verifiers' final values; 4 the swap for E2's proof; 5 the
//! signers' pieces of rho; 6 D's pieces of rho and t; 7 the signers' pieces of t; 8 the echo and seals; then a last
//! delivery to [Keygen::finish]. An import takes steps 0 and 1, the pieces of t at step 2, the echo and seals at
//! step 3, then the last delivery.
use crate::field::{Field, Fq11};
use crate::hash::{self, Key, Sid};
use crate::params::{K, L, LANES, LEVELS, PK_LEN, Q};
use crate::proof::{Coin, First, Prover, Second, Shape, accept, sent};
use crate::{Abort, Roles, draw, ext};
use mldsa::ring::{add, centre, mul, reduce, sub};
use mldsa::sample::expand_a;
use mldsa::{MAX_K, MAX_L, Matrix, Poly, Set, Stream};
use zeroize::{Zeroize, Zeroizing};

/// The field of the proofs of key generation.
type F = Fq11;

/// Coefficients of s1.
pub const S1_LEN: usize = L * 256;
/// Coefficients of s2, and of t.
pub const S2_LEN: usize = K * 256;
/// Coefficients of a piece: s1, then s2.
pub const COEFFS: usize = S1_LEN + S2_LEN;
/// Digits, two a coefficient: x at 2 c and x' at 2 c + 1.
pub const DIGITS: usize = 2 * COEFFS;
/// Dealt values: the part of [a = v] for digit d and v in {1, 2}, at 2 d + v - 1.
pub const DEALT: usize = 2 * DIGITS;

/// Bytes of a nonce.
const NONCE: usize = 32;
/// Bytes of 256 values below q at 23 bits each.
const PACKED: usize = 736;
/// Bytes of a digest of the chain of a proof.
const DIGEST: usize = 64;
/// Bytes of the digests that a prover sends its first verifier: the statement's, then one a level.
const CHAIN: usize = (LEVELS + 1) * DIGEST;
/// Bytes that the points of a whole chain read: its digests, the head of the weights' stream and five points.
const COINS: usize = CHAIN + 32 + LEVELS * F::BYTES;
/// Bytes of a verifier's final values: its factor, its share and the last coin.
const FINAL: usize = 3 * F::BYTES;
/// Bytes of a MAC of a link or of the keyed hash of an opening.
const TAG: usize = 32;
/// Bytes of an echo.
const ECHO: usize = 64;
/// Bytes of a seal.
pub const SEAL: usize = 64;
/// Bytes of a signer's digest of what it holds of the dealing.
const HELD: usize = 64;
/// Bytes of the digest of a run.
const RUN: usize = 64;
/// Bytes of the head of a reply of round 1: a label of 20 bytes, the sender's number and the digest of its run.
pub const HEAD: usize = 21 + RUN;

/// What a run does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Job {
    /// Key generation with no trusted party, in these roles.
    Generate(Roles),
    /// The import of a key that a dealer split.
    Import,
}

/// What a party keeps. Key i and piece i belong to the parties other than i, so entry party is zeros or empty. Keys,
/// salts and seal lie in boxes, so a move leaves no copy of them. A signer on two pieces in each other's place gives a
/// corrupt dealer the key, so the fields are private, and a caller reads them by the calls of the same names:
///
/// ```
/// fn read(share: &mut nunatak::keygen::Share) -> bool {
///     share.s1()[1] == share.s1()[2]
/// }
/// ```
///
/// ```compile_fail,E0616
/// fn swap(share: &mut nunatak::keygen::Share) {
///     share.s1.swap(1, 2);
/// }
/// ```
///
/// ```compile_fail,E0596
/// fn swap(share: &mut nunatak::keygen::Share) {
///     share.s1().swap(1, 2);
/// }
/// ```
pub struct Share {
    /// The party's number.
    pub(crate) party: usize,
    /// The pair keys.
    pub(crate) keys: Box<[[u8; 32]; 3]>,
    /// Piece i of s1: S1_LEN values mod q, coefficient j of polynomial p at 256 p + j.
    pub(crate) s1: [Vec<u32>; 3],
    /// Piece i of s2: S2_LEN values mod q.
    pub(crate) s2: [Vec<u32>; 3],
    /// The public key, in the encoding of FIPS 204.
    pub(crate) pk: Vec<u8>,
    /// t0, the low part of t, as S2_LEN values mod q.
    pub(crate) t0: Vec<u32>,
    /// The salt of the seal of each piece that the party holds, from that piece's pair key.
    pub(crate) salts: Box<[[u8; 32]; 3]>,
    /// The seal of the piece that the party lacks ([seal]), which both its holders sent; a repair checks a piece
    /// against it.
    pub(crate) seal: Box<[u8; SEAL]>,
}

impl Drop for Share {
    fn drop(&mut self) {
        self.keys.zeroize();
        self.salts.zeroize();
        self.seal.zeroize();
        for i in 0..3 {
            self.s1[i].zeroize();
            self.s2[i].zeroize();
        }
    }
}

/// A party's state during a run. Each step consumes it and gives the next. Its secrets lie in boxes and vectors, so
/// a caller that keeps it on the heap between steps frees no copy of them.
pub struct Keygen {
    /// An import has no roles. The job lies in a box, so that their unset room carries no bytes of the stack along.
    job: Box<Job>,
    party: usize,
    step: usize,
    /// The party's own seed ([own_seed]).
    own: Box<[u8; 32]>,
    nonce: [u8; 32],
    /// The broadcasts of rounds 0 and 1, by sender, which sid reads. The digest of the run reads those of round 0.
    heard: [[Vec<u8>; 3]; 2],
    /// The digest of what each signer holds of the dealing, as this party knows it ([Keygen::held_digest]).
    held: Box<[[u8; HELD]; 3]>,
    /// The pair keys: from step 2 on [pair_key] of each link's shared secret; before it, the shared secrets that
    /// this party encapsulated at step 1.
    keys: Box<[Key; 3]>,
    sid: Sid,
    pieces: [Vec<u32>; 3],
    work: Work,
    rho: [u8; 32],
    t: Vec<u32>,
    pk: Vec<u8>,
    t0: Vec<u32>,
    #[cfg(feature = "cheat")]
    lie: Option<Box<[usize; 3]>>,
}

/// A party before round 1, with the identity keys that its own seed read. Its calls are round 0 and round 1. A caller
/// cannot change the keys, nor reach round 1 in another way:
///
/// ```compile_fail,E0616
/// fn change(party: &mut nunatak::keygen::Listed) {
///     party.keys.swap(1, 2);
/// }
/// ```
///
/// ```compile_fail,E0616
/// fn open(party: nunatak::keygen::Listed) -> nunatak::keygen::Keygen {
///     party.state
/// }
/// ```
///
/// ```compile_fail,E0624
/// let _ = nunatak::keygen::Keygen::new;
/// ```
///
/// ```compile_fail,E0624
/// let _ = nunatak::keygen::Keygen::import;
/// ```
///
/// ```compile_fail,E0624
/// let _ = nunatak::keygen::Keygen::bind;
/// ```
///
#[cfg_attr(not(feature = "cheat"), doc = "```compile_fail,E0599")]
#[cfg_attr(feature = "cheat", doc = "```")]
/// let _ = nunatak::keygen::Listed::relisted;
/// ```
///
#[cfg_attr(not(feature = "cheat"), doc = "```compile_fail,E0599")]
#[cfg_attr(feature = "cheat", doc = "```")]
/// let _ = nunatak::keygen::Listed::reseeded;
/// ```
pub struct Listed {
    state: Keygen,
    keys: [Vec<u8>; 3],
}

/// A party between rounds 1 and 2, with the digest of its run. Its one call is [Bound::checked], by which the caller
/// states that it has checked both replies. The crate cannot see that check.
///
/// ```compile_fail,E0616
/// fn open(party: nunatak::keygen::Bound) -> nunatak::keygen::Keygen {
///     party.state
/// }
/// ```
pub struct Bound {
    state: Keygen,
    digest: [u8; RUN],
}

/// The values of generation that live from one step to a later one.
struct Work {
    /// x_J of each digit, for the seeds J whose digits a later step needs.
    digits: [Vec<u32>; 3],
    /// o^(1), the parts of the dealt bits from seed A.
    dealt1: Vec<u32>,
    /// o^(2) = [a = v] - o^(1), which D computes and E2 receives.
    dealt2: Vec<u32>,
    /// d_1, which E1 sends to E2.
    d1: Vec<u32>,
    /// This party's final values as a verifier of each proof: its factor, its share and the last coin.
    finals: Box<[[F; 3]; 3]>,
    /// The chain of digests of each proof that this party verifies, which the MAC of that proof's swap reads.
    chains: [Vec<u8>; 3],
    /// Openings that arrive before the step that takes them, by sender: a signer keeps the other's opening of
    /// rho from step 6 and D's opening of t from step 7.
    early: [Vec<u8>; 3],
    /// For unit tests: the party proves a statement with its first value raised by one, hashing and proving it as
    /// sent, so that only the relations can catch it.
    #[cfg(test)]
    skew: bool,
}

impl Drop for Keygen {
    fn drop(&mut self) {
        self.own.zeroize();
        self.keys.zeroize();
        self.held.zeroize();
        self.work.finals.zeroize();
        self.work.chains.zeroize();
        self.work.early.zeroize();
        self.t.zeroize();
        for i in 0..3 {
            self.pieces[i].zeroize();
            self.work.digits[i].zeroize();
        }
        self.work.dealt1.zeroize();
        self.work.dealt2.zeroize();
        self.work.d1.zeroize();
    }
}

/// What a prover sends: the digests of its chain to its first verifier, and its level messages to its second.
struct Messages {
    /// The digest of the statement and of each level.
    digests: Vec<u8>,
    /// The level messages, in order.
    levels: Vec<u8>,
}

impl Drop for Messages {
    fn drop(&mut self) {
        self.digests.zeroize();
        self.levels.zeroize();
    }
}

/// Three empty messages.
fn empty() -> [Vec<u8>; 3] {
    [Vec::new(), Vec::new(), Vec::new()]
}

/// The last step of a job, which [Keygen::finish] takes.
fn last_step(job: Job) -> usize {
    match job {
        Job::Generate(_) => 9,
        Job::Import => 4,
    }
}

/// Bytes of count values below q at 23 bits, for count a multiple of 256.
const fn packed(count: usize) -> usize {
    count / 256 * PACKED
}

/// Bytes of a party's part of a split before their digest: pk, t0 and two pieces.
const DEALT_BODY: usize = PK_LEN + packed(S2_LEN) + 2 * packed(COEFFS);
/// Bytes that [split] gives each party: pk, t0, two pieces and the digest that closes them.
pub const DEALT_LEN: usize = DEALT_BODY + DIGEST;

/// The length of the message from one party to another that a step's reply holds: its body and, from step 2 on,
/// the MAC of the link when the body is not empty. In rounds 0 and 1 a party's reply is one message to both others.
/// At step 1 this is the length of the ciphertexts, before which [Listed::bind] puts [HEAD] bytes.
pub fn length(job: Job, step: usize, from: usize, to: usize) -> usize {
    let n = body(job, step, from, to);
    if step >= 2 && n > 0 { n + TAG } else { n }
}

/// The length of the body of a message.
fn body(job: Job, step: usize, from: usize, to: usize) -> usize {
    if from > 2 || to > 2 || from == to {
        return 0;
    }
    match (job, step) {
        (_, 0) => NONCE + (2 - from) * ext::EK_LEN,
        (_, 1) => from * ext::CT_LEN,
        (Job::Import, 2) => opened_t(from, to),
        (Job::Import, 3) => ECHO + SEAL,
        (Job::Import, _) => 0,
        (Job::Generate(roles), _) => generated(roles, step, from, to),
    }
}

/// The lengths of the bodies of generation from step 2 on.
fn generated(roles: Roles, step: usize, from: usize, to: usize) -> usize {
    let (d, e1, e2) = (roles.dealer, roles.first, roles.second);
    match step {
        2 if from == d && to == e2 => packed(DEALT) + levels_len(0),
        2 if from == e1 && to == e2 => HELD + packed(COEFFS) + levels_len(1),
        2 if from != e2 => CHAIN,
        3 if from == e2 && to == d => CHAIN + FINAL,
        3 if from == e2 => HELD + packed(COEFFS) + levels_len(2) + FINAL,
        3 if to == e2 => FINAL,
        4 if from != e2 && to != e2 => FINAL,
        5 if from != d => TAG,
        6 if from == d => TAG + opened_t(from, to),
        7 if from != d => opened_t(from, to),
        8 => ECHO + SEAL,
        _ => 0,
    }
}

/// The length of an opening of piece to of t from party from: the values from party to + 1, a keyed hash from
/// party to + 2.
fn opened_t(from: usize, to: usize) -> usize {
    if from == (to + 1) % 3 { packed(S2_LEN) } else { TAG }
}

/// The bytes of all messages of a party's reply at a step, as [length] counts them (at step 1 without the head), and
/// 0 for a party above 2.
pub fn outbound(job: Job, step: usize, from: usize) -> usize {
    if from > 2 {
        return 0;
    }
    if step < 2 {
        length(job, step, from, (from + 1) % 3)
    } else {
        length(job, step, from, 0) + length(job, step, from, 1) + length(job, step, from, 2)
    }
}

/// The length of the message from one party that another receives at a step: what it sent at the step before.
fn expected(job: Job, step: usize, from: usize, to: usize) -> usize {
    if step == 0 { 0 } else { length(job, step - 1, from, to) }
}

/// The coordinator's work between rounds: turns the three replies of a step into each party's input for the next:
/// that round's number, one byte, then the messages to it from the others in increasing order of party. Order if
/// the step is the last or later, and Malformed if a reply has another length. The replies of [Listed::bind] are
/// Malformed here: the caller sends them to both others with their authentication, and [Bound::checked] takes them.
/// What step 1 gives on ciphertexts without heads is the input of a private step, which no public call takes.
pub fn relay(job: Job, step: usize, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    if step >= last_step(job) {
        return Err(Abort::Order);
    }
    if replies.len() != 3 {
        return Err(Abort::Malformed);
    }
    let mut ok = true;
    for from in 0..3 {
        ok &= replies[from].len() == outbound(job, step, from);
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    let mut inputs = Vec::new();
    for to in 0..3 {
        let mut input = Vec::new();
        input.push((step + 1) as u8);
        for from in 0..3 {
            let at = offset(job, step, from, to);
            input.extend_from_slice(&replies[from][at..at + length(job, step, from, to)]);
        }
        inputs.push(input);
    }
    Ok(inputs)
}

/// Where the message to party to starts in the reply of party from: at the start in rounds 0 and 1, whose reply is
/// one message to both others.
fn offset(job: Job, step: usize, from: usize, to: usize) -> usize {
    if step < 2 {
        return 0;
    }
    let mut at = 0;
    for other in 0..to {
        at += length(job, step, from, other);
    }
    at
}

/// The parties of proof p (0 for D's dealt values, 1 for E1's d_1, 2 for E2's d_2): prover, first verifier (who
/// knows the factors u and l1) and second verifier (who knows v and l2).
fn parties(roles: Roles, p: usize) -> (usize, usize, usize) {
    match p {
        0 => (roles.dealer, roles.first, roles.second),
        1 => (roles.first, roles.dealer, roles.second),
        _ => (roles.second, roles.dealer, roles.first),
    }
}

/// The shape of a lane of proof p: 704 relations of three products for D, 176 of four for a signer.
fn shape(p: usize) -> Shape {
    let mut products = Vec::new();
    let (count, each) = if p == 0 { (DEALT / LANES, 3) } else { (COEFFS / LANES, 4) };
    for _ in 0..count {
        products.push(each);
    }
    Shape { products }
}

/// x mod 3, for x below 6, with no branch.
fn mod3(x: u32) -> u32 {
    x.wrapping_sub(3u32.wrapping_mul(x.wrapping_add(1) >> 2))
}

/// 1 if x = y, and else 0, for numbers below 2^31, with no branch.
fn equal(x: u32, y: u32) -> u32 {
    let d = x ^ y;
    1 ^ ((d | d.wrapping_neg()) >> 31)
}

/// True if two byte strings are equal, with no early exit on their contents.
fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut d = 0u8;
    for i in 0..a.len() {
        d |= a[i] ^ b[i];
    }
    d == 0
}

/// (l_0, l_1, l_2) mod q for a digit's part x_C: the digit is l_0 + l_1 [a = 1] + l_2 [a = 2], so these are
/// (0, 1, 2), (1, 1, -1) or (2, -2, -1).
fn coefficients(xc: u32) -> [u32; 3] {
    let (c1, c2) = (equal(xc, 1), equal(xc, 2));
    [xc, sub(1, 3u32.wrapping_mul(c2)), sub(2, 3u32.wrapping_mul(c1.wrapping_add(c2)))]
}

/// -x mod q for each value.
fn negated(x: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(x.len());
    for i in 0..x.len() {
        out.push(sub(0, x[i]));
    }
    out
}

/// Appends values below q at 23 bits each (SimpleBitPack by polynomials). The count is a multiple of 256.
fn pack(values: &[u32], out: &mut Vec<u8>) {
    let mut poly: Poly = [0; 256];
    let mut bytes = [0u8; PACKED];
    for p in 0..values.len() / 256 {
        for j in 0..256 {
            poly[j] = values[256 * p + j];
        }
        mldsa::encode::pack(&poly, 23, &mut bytes, 0);
        out.extend_from_slice(&bytes);
    }
    poly.zeroize();
    bytes.zeroize();
}

/// Reads count values at 23 bits; Malformed for another length or a value of q or more.
fn unpack(bytes: &[u8], count: usize) -> Result<Vec<u32>, Abort> {
    if bytes.len() != packed(count) {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(count);
    let mut above = 0u32;
    for p in 0..count / 256 {
        let mut poly = mldsa::encode::unpack(bytes, PACKED * p, 23);
        for j in 0..256 {
            above |= (Q - 1).wrapping_sub(poly[j]) >> 31;
            out.push(poly[j]);
        }
        poly.zeroize();
    }
    if ct::open(above) == 0 {
        Ok(out)
    } else {
        out.zeroize();
        Err(Abort::Malformed)
    }
}

/// a followed by b, in a vector of the exact size, since a vector that grows frees its old block unwiped.
fn joined(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out
}

/// Wipes the plain bodies of a step's messages.
fn wipe(parts: &mut [Vec<u8>; 3]) {
    for i in 0..3 {
        parts[i].zeroize();
    }
}

/// True if party is a signer of a generation, whose MACs read its digest of the dealing.
fn signer(job: Job, party: usize) -> bool {
    match job {
        Job::Generate(roles) => party != roles.dealer,
        Job::Import => false,
    }
}

/// True if the message from one party to another at a step is a signer's first to the other signer, which carries
/// the sender's digest of the dealing at its head: E1's at step 2 and E2's at step 3.
fn carries_held(job: Job, step: usize, from: usize, to: usize) -> bool {
    match job {
        Job::Generate(roles) => {
            (step == 2 && from == roles.first && to == roles.second)
                || (step == 3 && from == roles.second && to == roles.first)
        }
        Job::Import => false,
    }
}

/// The proof whose final the message from one party to another at a step carries, if any: at step 3 those between
/// E2 and E1 (proof 0) and between E2 and D (proof 1), at step 4 those between D and E1 (proof 2). The two ends of
/// such a message are the two verifiers of that proof.
fn final_of(job: Job, step: usize, from: usize, to: usize) -> Option<usize> {
    let roles = match job {
        Job::Generate(roles) => roles,
        Job::Import => return None,
    };
    let (d, e1, e2) = (roles.dealer, roles.first, roles.second);
    if step == 3 && between(from, to, e1, e2) {
        Some(0)
    } else if step == 3 && between(from, to, d, e2) {
        Some(1)
    } else if step == 4 && between(from, to, d, e1) {
        Some(2)
    } else {
        None
    }
}

/// True if a message from one party to another runs between x and y, either way.
fn between(from: usize, to: usize, x: usize, y: usize) -> bool {
    (from == x && to == y) || (from == y && to == x)
}

/// True if an input is one of round step: empty at step 0, and from step 1 on headed by the step's number.
fn this_round(step: usize, incoming: &[u8]) -> bool {
    if step == 0 { incoming.is_empty() } else { !incoming.is_empty() && incoming[0] as usize == step }
}

/// The stream of a party's own seed for one purpose. No session exists yet, so the PRF takes the empty name.
fn own(seed: &[u8; 32], label: &[u8], number: u32) -> Stream {
    hash::stream(seed, &[0; 64], label, number)
}

/// A party's own seed: the first 32 bytes of the digest, under the caller's lasting secret of the party's identity,
/// of the label, the caller's fresh seed, the byte of the roles (0 for an import), the party's number and the three
/// identity keys, each after its length. So a party that knows or chose the fresh seed, but not that secret, cannot
/// tell what the party draws, and a fresh seed that repeats under other roles, number or keys gives other draws.
fn own_seed(roles: u8, party: usize, keys: &[Vec<u8>; 3], seed: &[u8; 32], identity: &[u8; 32]) -> [u8; 32] {
    let mut fields = Vec::with_capacity(96 + keys[0].len() + keys[1].len() + keys[2].len());
    fields.extend_from_slice(b"nunatak/keygen-identity");
    fields.extend_from_slice(seed);
    fields.push(roles);
    fields.push(party as u8);
    for k in 0..3 {
        fields.extend_from_slice(&(keys[k].len() as u64).to_le_bytes());
        fields.extend_from_slice(&keys[k]);
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&hash::digest(identity, &fields)[..32]);
    fields.zeroize();
    out
}

/// The pair key of a link in a session: the first 32 bytes of F(ss; sid, "nunatak/keygen-pair", 0) for the link's
/// shared secret ss of ML-KEM. So a copy of a party that reaches another session holds another pair key, even on a
/// link whose shared secret it kept.
fn pair_key(secret: &Key, sid: &Sid) -> Key {
    let mut key = [0u8; 32];
    hash::stream(secret, sid, b"nunatak/keygen-pair", 0).squeeze(&mut key);
    key
}

/// Slots in one lane of proof p.
fn slots(p: usize) -> usize {
    if p == 0 { 3 * DEALT / LANES } else { 4 * COEFFS / LANES }
}

/// The bytes that the prover of proof p sends its second verifier at each level.
fn level_sizes(p: usize) -> [usize; LEVELS] {
    let values = sent(slots(p));
    let mut sizes = [0; LEVELS];
    for i in 0..LEVELS {
        sizes[i] = values[i] * F::BYTES;
    }
    sizes
}

/// The bytes of all levels of proof p.
fn levels_len(p: usize) -> usize {
    let sizes = level_sizes(p);
    let mut sum = 0;
    for i in 0..LEVELS {
        sum += sizes[i];
    }
    sum
}

/// The chain of a proof at its start, g_0: the digest, at place 0, of the second verifier's statement. It has room for
/// the whole chain.
fn start_chain(sid: &Sid, p: usize, salt: &Key, statement: &[u8]) -> Vec<u8> {
    let mut chain = Vec::with_capacity(CHAIN);
    chain.extend_from_slice(&named_digest(salt, sid, p, 0, statement));
    chain
}

/// A digest of proof p's chain at a place (0 for the statement, 1 to 5 for the levels): under the salt, of sid, the
/// proof's number and the place (one byte each), then the data, so that one call of the oracle tests a salt for one
/// session and one place alone.
fn named_digest(salt: &Key, sid: &Sid, p: usize, place: usize, data: &[u8]) -> [u8; DIGEST] {
    let mut named = Vec::with_capacity(66 + data.len());
    named.extend_from_slice(sid);
    named.push(p as u8);
    named.push(place as u8);
    named.extend_from_slice(data);
    let out = hash::digest(salt, &named);
    named.zeroize();
    out
}

/// The coin of a level: at the first, the oracle on sid and g_0, whose stream gives the weights; a point after.
fn coin(sid: &Sid, chain: &[u8], level: usize) -> Coin<F> {
    if level == 0 {
        let mut first = [0u8; DIGEST];
        first.copy_from_slice(&chain[..DIGEST]);
        Coin::Oracle(*sid, first)
    } else {
        Coin::Point(point(sid, chain))
    }
}

/// The last coin, at which the verifiers end.
fn last_coin(sid: &Sid, chain: &[u8]) -> F {
    point(sid, chain)
}

/// The point that follows a chain of digests g_0 .. g_i, for i at least 1. Each point reads the coins before it:
/// rho_i is drawn from H'(sid, x_i), where x_1 is g_0, the first 32 bytes of H'(sid, g_0) and g_1, and x_(j+1) is
/// x_j, the bytes of rho_j and g_(j+1). So a prover cannot ask for a later coin before it holds the earlier ones.
fn point(sid: &Sid, chain: &[u8]) -> F {
    let count = chain.len() / DIGEST;
    let mut input = Vec::with_capacity(COINS);
    input.extend_from_slice(&chain[..DIGEST]);
    input.extend_from_slice(&hash::coin_head(sid, &chain[..DIGEST]));
    let mut rho = F::zero();
    let mut bytes = [0u8; F::BYTES];
    for i in 1..count {
        input.extend_from_slice(&chain[DIGEST * i..DIGEST * (i + 1)]);
        rho = F::point(sid, &input);
        rho.to_bytes(&mut bytes);
        input.extend_from_slice(&bytes);
    }
    input.zeroize();
    rho
}

/// D's factors for its relations at E1: [x_A = i] for i in Z_3, for digit d and bit v at 3 (2 d + v - 1) + i.
fn bits_first(xa: &[u32]) -> Vec<u32> {
    let mut u = Vec::with_capacity(3 * DEALT);
    for d in 0..DIGITS {
        for _ in 0..2 {
            for i in 0..3 {
                u.push(equal(xa[d], i));
            }
        }
    }
    u
}

/// D's factors at E2: [x_B = v - i], so that the sum over i of the products is [x_A + x_B = v].
fn bits_second(xb: &[u32]) -> Vec<u32> {
    let mut v = Vec::with_capacity(3 * DEALT);
    for d in 0..DIGITS {
        for bit in 1..3 {
            for i in 0..3 {
                v.push(equal(xb[d], mod3(bit + 3 - i)));
            }
        }
    }
    v
}

/// o^(2) = [a = v] - o^(1) for a = x_A + x_B mod 3.
fn dealt(xa: &[u32], xb: &[u32], dealt1: &[u32]) -> Vec<u32> {
    let mut dealt2 = Vec::with_capacity(DEALT);
    for d in 0..DIGITS {
        let a = mod3(xa[d].wrapping_add(xb[d]));
        dealt2.push(sub(equal(a, 1), dealt1[2 * d]));
        dealt2.push(sub(equal(a, 2), dealt1[2 * d + 1]));
    }
    dealt2
}

/// A signer's factors at D: 3 o_1, 3 o_2, o'_1, o'_2 of coefficient c at 4 c, from one part of the dealt bits.
fn dealt_factors(dealt: &[u32]) -> Vec<u32> {
    let mut u = Vec::with_capacity(DEALT);
    for i in 0..DEALT {
        let weight = 3 - 2 * ((i as u32 >> 1) & 1);
        u.push(mul(weight, dealt[i]));
    }
    u
}

/// A signer's factors at the other signer: l_1, l_2 of digit 2 c, then of digit 2 c + 1, at 4 c.
fn digit_factors(xc: &[u32]) -> Vec<u32> {
    let mut v = Vec::with_capacity(DEALT);
    for d in 0..DIGITS {
        let l = coefficients(xc[d]);
        v.push(l[1]);
        v.push(l[2]);
    }
    v
}

/// A signer's message: the sum of its four products for each coefficient, less its piece.
fn signer_values(u: &[u32], v: &[u32], piece: &[u32]) -> Vec<u32> {
    let mut d = Vec::with_capacity(COEFFS);
    for c in 0..COEFFS {
        let mut sum = 0u64;
        for t in 4 * c..4 * c + 4 {
            sum = sum.wrapping_add((u[t] as u64).wrapping_mul(v[t] as u64));
        }
        d.push(sub(reduce(sum), piece[c]));
    }
    d
}

/// s_C = d_1 + d_2 + 3 l_0 + l'_0 - 4 for each coefficient, where l_0 = x_C.
fn third_piece(d1: &[u32], d2: &[u32], xc: &[u32]) -> Vec<u32> {
    let mut s = Vec::with_capacity(COEFFS);
    for c in 0..COEFFS {
        let digits = 3u32.wrapping_mul(xc[2 * c]).wrapping_add(xc[2 * c + 1]);
        s.push(add(add(d1[c], d2[c]), sub(digits, 4)));
    }
    s
}

/// The polynomials of a vector of values.
fn polys(values: &[u32], count: usize) -> [Poly; MAX_K] {
    let mut out = [[0; 256]; MAX_K];
    for p in 0..count {
        for j in 0..256 {
            out[p][j] = values[256 * p + j];
        }
    }
    out
}

/// The values of a vector of polynomials.
fn values(polys: &[Poly], count: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(256 * count);
    for p in 0..count {
        for j in 0..256 {
            out.push(polys[p][j]);
        }
    }
    out
}

/// t_J = A s1_J + s2_J of a piece.
fn public_piece(a: &Matrix, piece: &[u32]) -> Vec<u32> {
    let mut s1: [Poly; MAX_L] = [[0; 256]; MAX_L];
    for p in 0..L {
        for j in 0..256 {
            s1[p][j] = piece[256 * p + j];
        }
    }
    let mut t = [[0; 256]; MAX_K];
    a.times(&s1, &mut t);
    s1.zeroize();
    let mut out = Vec::with_capacity(S2_LEN);
    for i in 0..S2_LEN {
        out.push(add(t[i / 256][i % 256], piece[S1_LEN + i]));
    }
    out
}

/// pk and t0 of rho and t.
fn split_public(rho: &[u8; 32], t: &[u32]) -> (Vec<u8>, Vec<u32>) {
    let mut t = polys(t, K);
    let mut pk = [0u8; PK_LEN];
    mldsa::sign::split_public(Set::MlDsa65, rho, &mut t, &mut pk);
    (pk.to_vec(), values(&t, K))
}

/// True if each value of t0 is the low part of a Power2Round: in (-2^12, 2^12] mod q.
fn low_part(t0: &[u32]) -> bool {
    let mut outside = 0u32;
    for i in 0..t0.len() {
        let c = centre(t0[i]);
        outside |= (c.wrapping_add(4095) as u32 | 4096i32.wrapping_sub(c) as u32) >> 31;
    }
    ct::open(outside) == 0
}

/// True if each value of a vector mod q lies in [-4, 4].
fn short(s: &[u32]) -> bool {
    let mut outside = 0u32;
    for i in 0..s.len() {
        outside |= add(s[i], 4).wrapping_add(0x7fff_fff7) >> 31;
    }
    ct::open(outside) == 0
}

/// The seed of the pieces: the first 32 bytes of the digest, under the owner's seed, of the label, the secret key and
/// the identity keys, each after its length.
fn split_seed(sk: &[u8], seed: &[u8; 32], keys: &[Vec<u8>; 3]) -> [u8; 32] {
    let mut data = Vec::with_capacity(64 + sk.len() + keys[0].len() + keys[1].len() + keys[2].len());
    data.extend_from_slice(b"nunatak/keygen-owner");
    data.extend_from_slice(sk);
    for j in 0..3 {
        data.extend_from_slice(&(keys[j].len() as u64).to_le_bytes());
        data.extend_from_slice(&keys[j]);
    }
    let mut long = hash::digest(seed, &data);
    let mut out = [0u8; 32];
    out.copy_from_slice(&long[..32]);
    long.zeroize();
    data.zeroize();
    out
}

/// The owner of an import: splits a stock secret key for the holders of the identity keys 0, 1 and 2, as split_on does,
/// on a seed that reads the caller's seed, the key and the list. So a seed that repeats on another key or list gives
/// other pieces, and one that repeats on the same gives the same bytes. The seed is fresh and secret all the same.
/// Malformed if sk has another length, an identity key is empty or two are equal, and as in split_on.
pub fn split(sk: &[u8], seed: &[u8; 32], keys: &[Vec<u8>; 3]) -> Result<[Zeroizing<Vec<u8>>; 3], Abort> {
    ct::wiped!(16384, {
        if sk.len() != Set::MlDsa65.sk_len() || !distinct(keys) {
            return Err(Abort::Malformed);
        }
        let mut drawn = split_seed(sk, seed, keys);
        let dealt = split_on(sk, &drawn);
        drawn.zeroize();
        dealt
    })
}

/// The dealer of an import: splits a stock secret key of ML-DSA-65 (FIPS 204 encoding) into three pieces, uniform
/// mod q, that sum to s1 and s2, and gives each party its bytes: pk, t0 packed, its two pieces in increasing order,
/// and [handing_digest] of these. Two pieces follow from the seed alone, which split forms, and the third is the
/// rest. The caller carries each party's bytes on a private link that is authenticated at both ends. Any two parties'
/// bytes give the key, so they come back in holders that wipe them when dropped, and the copies of s1, s2 and K here
/// are wiped on every path.
/// Malformed if sk has another length, a coefficient of s1 or s2 lies outside [-4, 4], or tr or t0 differs from what
/// the key gives.
fn split_on(sk: &[u8], seed: &[u8; 32]) -> Result<[Zeroizing<Vec<u8>>; 3], Abort> {
    ct::wiped!(160 << 10, {
        if sk.len() != Set::MlDsa65.sk_len() {
            return Err(Abort::Malformed);
        }
        let mut parts = mldsa::encode::sk_decode(Set::MlDsa65, sk);
        let mut s = Zeroizing::new(Vec::with_capacity(COEFFS));
        for p in 0..L {
            s.extend_from_slice(&parts.s1[p]);
        }
        for p in 0..K {
            s.extend_from_slice(&parts.s2[p]);
        }
        parts.key.zeroize();
        parts.s1.zeroize();
        parts.s2.zeroize();
        let mut t = public_piece(&expand_a(Set::MlDsa65, &parts.rho), &s);
        let (mut pk, mut t0) = split_public(&parts.rho, &t);
        t.zeroize();
        let mut given = values(&parts.t0, K);
        let same_t0 = same_values(&t0, &given);
        given.zeroize();
        if !short(&s) || !ct::open(same(&mldsa::hash::tr(&pk), &parts.tr) && same_t0) {
            // Under a damaged rho these two give s1 beside the true public key and t0.
            pk.zeroize();
            t0.zeroize();
            return Err(Abort::Malformed);
        }
        let mut pieces = share_out(&s, seed);
        let dealt = [
            Zeroizing::new(closed_bytes(&pk, &t0, &pieces, 0)),
            Zeroizing::new(closed_bytes(&pk, &t0, &pieces, 1)),
            Zeroizing::new(closed_bytes(&pk, &t0, &pieces, 2)),
        ];
        for i in 0..3 {
            pieces[i].zeroize();
        }
        Ok(dealt)
    })
}

/// True if two vectors of values are equal, with no early exit on their contents.
fn same_values(a: &[u32], b: &[u32]) -> bool {
    let mut d = (a.len() ^ b.len()) as u32;
    for i in 0..a.len() {
        d |= a[i] ^ b[i];
    }
    d == 0
}

/// Three pieces, uniform mod q, that sum to s: two from the dealer's seed, and the third the rest.
fn share_out(s: &[u32], seed: &[u8; 32]) -> [Vec<u32>; 3] {
    let first = dealer_piece(seed, 0);
    let second = dealer_piece(seed, 1);
    let mut third = Vec::with_capacity(COEFFS);
    for c in 0..COEFFS {
        third.push(sub(sub(s[c], first[c]), second[c]));
    }
    [first, second, third]
}

/// Piece i of the dealer's split, drawn from its seed.
fn dealer_piece(seed: &[u8; 32], i: u32) -> Vec<u32> {
    let mut stream = own(seed, b"nunatak/keygen-split", i);
    let mut piece = Vec::with_capacity(COEFFS);
    for _ in 0..COEFFS {
        piece.push(draw::below_q(&mut stream));
    }
    piece
}

/// The digest that closes the bytes of a party of a split: SHA3-512 of the label, the party's number and the bytes. It
/// has no key, so it stops slips of a host and faults at rest, and not a writer who forms it again.
fn handing_digest(party: usize, body: &[u8]) -> [u8; DIGEST] {
    let mut data = Vec::with_capacity(32 + body.len());
    data.extend_from_slice(b"nunatak/keygen-handing");
    data.push(party as u8);
    data.extend_from_slice(body);
    let digest = hash::sid(&data);
    data.zeroize();
    digest
}

/// The bytes that the dealer gives party i, with their digest.
fn closed_bytes(pk: &[u8], t0: &[u32], pieces: &[Vec<u32>; 3], i: usize) -> Vec<u8> {
    let mut out = dealt_bytes(pk, t0, pieces, i);
    let digest = handing_digest(i, &out);
    out.extend_from_slice(&digest);
    out
}

/// True if dealt bytes of the full length end with the digest of this party's number and the bytes before it.
fn closed(party: usize, dealt: &[u8]) -> bool {
    ct::open(same(&handing_digest(party, &dealt[..DEALT_BODY]), &dealt[DEALT_BODY..]))
}

/// pk, t0 and the two pieces other than i, in increasing order, with room for their digest.
fn dealt_bytes(pk: &[u8], t0: &[u32], pieces: &[Vec<u32>; 3], i: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(DEALT_LEN);
    out.extend_from_slice(pk);
    pack(t0, &mut out);
    for j in 0..3 {
        if j != i {
            pack(&pieces[j], &mut out);
        }
    }
    out
}

impl Listed {
    /// Party party of key generation in these roles, among the holders of the public identity keys of parties 0, 1
    /// and 2, which the caller gives from its own knowledge. It draws from the caller's seed, which must be fresh,
    /// hashed with roles, number and keys under identity, the caller's lasting secret of the party's identity
    /// ([own_seed]), at the caller's clock, a number that grows from one start of a party to the next, across restarts
    /// too. The public keys are apart from that secret. None unless party is 0, 1 or 2 and the roles are 0, 1 and 2
    /// in some order.
    pub fn new(
        party: usize,
        roles: Roles,
        keys: &[Vec<u8>; 3],
        seed: &[u8; 32],
        identity: &[u8; 32],
        clock: u64,
    ) -> Option<Listed> {
        ct::wiped!(65536, {
            if !roles.valid() {
                return None;
            }
            let mut mine = own_seed(roles.byte(), party, keys, seed, identity);
            let state = Keygen::new(party, roles, &mine, clock);
            mine.zeroize();
            match state {
                Some(state) => Some(Listed { state, keys: copy_of(keys) }),
                None => None,
            }
        })
    }

    /// Party party of an import, with the bytes that [split] dealt it, and keys, seed, secret and clock as in
    /// [Listed::new]. Malformed for another length, a digest that is not that of this number and these bytes, a value
    /// out of range, and a t0 that pk does not give back.
    pub fn import(
        party: usize,
        dealt: &[u8],
        keys: &[Vec<u8>; 3],
        seed: &[u8; 32],
        identity: &[u8; 32],
        clock: u64,
    ) -> Result<Listed, Abort> {
        ct::wiped!(65536, {
            let mut mine = own_seed(0, party, keys, seed, identity);
            let state = Keygen::import(party, dealt, &mine, clock);
            mine.zeroize();
            Ok(Listed { state: state?, keys: copy_of(keys) })
        })
    }

    /// Round 0, whose input is empty: the message to both others. Order on another input, and after round 0.
    pub fn round(self, incoming: &[u8]) -> Result<(Listed, Vec<u8>), Abort> {
        ct::wiped!(98304, {
            let (state, reply) = self.state.round(incoming)?;
            Ok((Listed { state, keys: self.keys }, reply))
        })
    }

    /// Round 1, on the input that [relay] gives after round 0, which needs no authentication. The reply is the head,
    /// with the digest of the run as this party saw it, then the ciphertexts. The caller authenticates the whole
    /// reply, in one authentication under this party's identity key, and sends it to both others. Order before round
    /// 0, then Malformed if an identity key is empty or two are equal, then Order on the input of another round, and
    /// Malformed on another length or on an encapsulation key that fails the test of FIPS 203 or is blank.
    pub fn bind(self, incoming: &[u8]) -> Result<(Bound, Vec<u8>), Abort> {
        ct::wiped!(98304, { self.state.bind(&self.keys, incoming) })
    }

    /// The party with the fault of [Keygen::with_fault].
    #[cfg(feature = "cheat")]
    pub fn with_fault(self, step: usize, to: usize, at: usize) -> Listed {
        Listed { state: self.state.with_fault(step, to, at), keys: self.keys }
    }

    /// The party before round 0 on a given own seed, for tests that fix the draws of a run.
    #[cfg(feature = "cheat")]
    pub fn reseeded(mut self, mine: &[u8; 32], clock: u64) -> Listed {
        self.state.nonce = Keygen::blank(self.state.party, &Job::Import, mine, clock).nonce;
        *self.state.own = *mine;
        self
    }

    /// The party with another list for round 1 than its seed read, for tests of what the rule on the list prevents.
    #[cfg(feature = "cheat")]
    pub fn relisted(self, keys: &[Vec<u8>; 3]) -> Listed {
        Listed { state: self.state, keys: keys.clone() }
    }

    /// A copy of this state, as [Keygen::copied] makes one.
    #[cfg(feature = "cheat")]
    pub fn copied(&self) -> Listed {
        Listed { state: self.state.copied(), keys: self.keys.clone() }
    }
}

/// A copy of the three identity keys.
fn copy_of(keys: &[Vec<u8>; 3]) -> [Vec<u8>; 3] {
    [keys[0].to_vec(), keys[1].to_vec(), keys[2].to_vec()]
}

impl Keygen {
    /// The state of a generation on this own seed. None unless party and roles are in range.
    fn new(party: usize, roles: Roles, mine: &[u8; 32], clock: u64) -> Option<Keygen> {
        let valid = Roles::new(roles.dealer, roles.first, roles.second);
        if party > 2 || valid.is_none() {
            return None;
        }
        Some(Keygen::blank(party, &Job::Generate(roles), mine, clock))
    }

    /// The state of an import on this own seed, after the tests of [Listed::import].
    fn import(party: usize, dealt: &[u8], mine: &[u8; 32], clock: u64) -> Result<Keygen, Abort> {
        if party > 2 || dealt.len() != DEALT_LEN || !closed(party, dealt) {
            return Err(Abort::Malformed);
        }
        Keygen::read_dealt(party, &dealt[..DEALT_BODY], mine, clock)
    }

    /// The state of an import from the bytes before their digest, for a party below 3.
    fn read_dealt(party: usize, dealt: &[u8], mine: &[u8; 32], clock: u64) -> Result<Keygen, Abort> {
        let mut state = Keygen::blank(party, &Job::Import, mine, clock);
        let mut at = PK_LEN + packed(S2_LEN);
        state.t0 = unpack(&dealt[PK_LEN..at], S2_LEN)?;
        let mut ok = low_part(&state.t0);
        for j in 0..3 {
            if j != party {
                match unpack(&dealt[at..at + packed(COEFFS)], COEFFS) {
                    Ok(piece) => state.pieces[j] = piece,
                    Err(_) => ok = false,
                }
                at += packed(COEFFS);
            }
        }
        if !ok {
            return Err(Abort::Malformed);
        }
        state.pk = dealt[..PK_LEN].to_vec();
        state.whole_t();
        let (pk, t0) = split_public(&state.rho, &state.t);
        if !ct::open(same(&pk, &state.pk) & same_values(&t0, &state.t0)) {
            return Err(Abort::Malformed);
        }
        Ok(state)
    }

    /// A state before step 0, with the party's own seed and nonce: the hedge of its own seed and the clock under a
    /// key from that seed, since no pair key exists yet. The job comes by reference, so that the box of an import is
    /// filled from a constant and not from a frame.
    fn blank(party: usize, job: &Job, mine: &[u8; 32], clock: u64) -> Keygen {
        let mut key = [0u8; 32];
        own(mine, b"nunatak/keygen-hedge", 0).squeeze(&mut key);
        let nonce = hash::hedge(mine, clock, &key);
        key.zeroize();
        ct::open_slice(&nonce);
        let zero = F::zero();
        let work = Work {
            digits: [Vec::new(), Vec::new(), Vec::new()],
            dealt1: Vec::new(),
            dealt2: Vec::new(),
            d1: Vec::new(),
            finals: Box::new([[zero; 3]; 3]),
            chains: empty(),
            early: [Vec::new(), Vec::new(), Vec::new()],
            #[cfg(test)]
            skew: false,
        };
        Keygen {
            job: Box::new(*job),
            party,
            step: 0,
            own: Box::new(*mine),
            nonce,
            heard: [empty(), empty()],
            held: Box::new([[0; HELD]; 3]),
            keys: Box::new([[0; 32]; 3]),
            sid: [0; 64],
            pieces: [Vec::new(), Vec::new(), Vec::new()],
            work,
            rho: [0; 32],
            t: Vec::new(),
            pk: Vec::new(),
            t0: Vec::new(),
            #[cfg(feature = "cheat")]
            lie: None,
        }
    }

    /// rho and t = t1 2^13 + t0 of a dealt key.
    fn whole_t(&mut self) {
        let mut t1 = [[0; 256]; MAX_K];
        self.rho = mldsa::encode::pk_decode(Set::MlDsa65, &self.pk, &mut t1);
        ct::open_slice(&self.rho);
        let mut t = Vec::with_capacity(S2_LEN);
        for i in 0..S2_LEN {
            t.push(add(t1[i / 256][i % 256] << 13, self.t0[i]));
        }
        self.t = t;
    }

    /// A round from 3 on, and round 0 for [Listed::round]: takes the step's input (empty at step 0, and after it what
    /// [relay] gives) and gives the reply. Rounds 1 and 2 are [Listed::bind] and [Bound::checked], and Order here. A
    /// party that refuses its input gives an error, and its state is dropped.
    pub fn round(self, incoming: &[u8]) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(98304, {
            if self.step == 1 || self.step == 2 {
                return Err(Abort::Order);
            }
            self.advance(incoming)
        })
    }

    /// Round 1 on these identity keys, for [Listed::bind].
    fn bind(self, keys: &[Vec<u8>; 3], incoming: &[u8]) -> Result<(Bound, Vec<u8>), Abort> {
        if self.step != 1 {
            return Err(Abort::Order);
        }
        if !distinct(keys) {
            return Err(Abort::Malformed);
        }
        let (state, ciphertexts) = self.advance(incoming)?;
        let digest = run_digest(*state.job, keys, &state.heard[0]);
        let mut reply = head(state.party, &digest);
        reply.extend_from_slice(&ciphertexts);
        Ok((Bound { state, digest }, reply))
    }

    /// The run's sid, which round 2 has fixed, in a generation and an import alike. The caller reads it before finish,
    /// which takes the Keygen, and keeps it with the share for the report of an import to its owner, which carries
    /// more than sid (the specification's duties of the caller).
    pub fn sid(&self) -> Option<Sid> {
        if self.sid == [0u8; 64] { None } else { Some(self.sid) }
    }

    /// The step that is due, on its input: at step 2 the round's number and the ciphertexts without their heads.
    fn advance(mut self, incoming: &[u8]) -> Result<(Keygen, Vec<u8>), Abort> {
        if self.step >= last_step(*self.job) {
            return Err(Abort::Order);
        }
        let mut parts = self.receive(incoming)?;
        let out = self.act(&parts);
        wipe(&mut parts);
        let mut out = out?;
        let reply = self.send(&mut out);
        self.step += 1;
        Ok((self, reply))
    }

    /// The last delivery: checks the two echoes (Mac) and that both holders of the missing piece sent the same seal
    /// (Key), and gives the share.
    pub fn finish(mut self, incoming: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(16384, {
            if self.step != last_step(*self.job) {
                return Err(Abort::Order);
            }
            let mut parts = self.receive(incoming)?;
            let kept = self.keep(&parts);
            wipe(&mut parts);
            kept
        })
    }

    /// The checks of the last delivery on its messages, and the share.
    fn keep(&self, parts: &[Vec<u8>; 3]) -> Result<Share, Abort> {
        let mut ok = true;
        for j in 0..3 {
            if j != self.party {
                ok &= same(&self.echo_tag(j, self.party), &parts[j][..ECHO]);
            }
        }
        if !ct::open(ok) {
            return Err(Abort::Mac);
        }
        let (first, second) = (&parts[(self.party + 1) % 3][ECHO..], &parts[(self.party + 2) % 3][ECHO..]);
        if !ct::open(same(first, second)) {
            return Err(Abort::Key);
        }
        let mut seal = [0u8; SEAL];
        seal.copy_from_slice(first);
        Ok(self.share(seal))
    }

    /// The share that the party keeps, with the seal of its missing piece.
    fn share(&self, seal: [u8; SEAL]) -> Share {
        let mut s1 = [Vec::new(), Vec::new(), Vec::new()];
        let mut s2 = [Vec::new(), Vec::new(), Vec::new()];
        let mut salts = [[0u8; 32]; 3];
        for j in 0..3 {
            if j != self.party {
                s1[j] = self.pieces[j][..S1_LEN].to_vec();
                s2[j] = self.pieces[j][S1_LEN..].to_vec();
                salts[j] = self.salt_of(j);
            }
        }
        let (pk, t0) = (self.pk.to_vec(), self.t0.to_vec());
        let (keys, salts, seal) = (Box::new(*self.keys), Box::new(salts), Box::new(seal));
        Share { party: self.party, keys, s1, s2, pk, t0, salts, seal }
    }

    /// The work of a step, as the messages to each party.
    fn act(&mut self, parts: &[Vec<u8>; 3]) -> Result<[Vec<u8>; 3], Abort> {
        match (*self.job, self.step) {
            (_, 0) => Ok(self.hello()),
            (_, 1) => self.encapsulate(parts),
            (Job::Import, 2) => {
                self.decapsulate(parts)?;
                Ok(self.t_openings())
            }
            (Job::Import, 3) => {
                let me = self.party;
                self.take_t(&parts[(me + 1) % 3], &parts[(me + 2) % 3])?;
                Ok(self.echo())
            }
            (Job::Generate(roles), 2) => {
                self.decapsulate(parts)?;
                self.start(roles)
            }
            (Job::Generate(roles), 3) => self.answer(roles, parts),
            (Job::Generate(roles), 4) => self.settle(roles, parts),
            (Job::Generate(roles), 5) => {
                self.close(roles, parts)?;
                if self.party == roles.dealer { Ok(empty()) } else { Ok(self.rho_openings()) }
            }
            (Job::Generate(roles), 6) => self.dealer_opens(roles, parts),
            (Job::Generate(roles), 7) => self.signers_open(roles, parts),
            (Job::Generate(roles), 8) => {
                self.last_piece(roles, parts)?;
                Ok(self.echo())
            }
            _ => Err(Abort::Order),
        }
    }

    /// Splits an input into the messages from each party: Order unless it is this round's (empty at step 0, and
    /// after it headed by the round's number). From step 3 on, each message is (body xor pad) and a tag: this takes
    /// off the pad that the tag names and checks the tag on the body.
    fn receive(&mut self, incoming: &[u8]) -> Result<[Vec<u8>; 3], Abort> {
        if !this_round(self.step, incoming) {
            return Err(Abort::Order);
        }
        let head = if self.step == 0 { 0 } else { 1 };
        let mut total = head;
        for from in 0..3 {
            total += expected(*self.job, self.step, from, self.party);
        }
        if incoming.len() != total {
            return Err(Abort::Malformed);
        }
        let mut parts = empty();
        let mut at = head;
        let mut ok = true;
        for from in 0..3 {
            let n = expected(*self.job, self.step, from, self.party);
            if self.step > 2 && n > 0 {
                let (key, place) = (3 - from - self.party, 3 * (self.step - 1) + from);
                let tag = &incoming[at + n - TAG..at + n];
                parts[from] = incoming[at..at + n - TAG].to_vec();
                self.pad(key, place, tag, &mut parts[from]);
                self.take_held(from, &parts[from]);
                ok &= same(&self.link_tag(self.step - 1, from, self.party, &parts[from]), tag);
            } else {
                parts[from] = incoming[at..at + n].to_vec();
            }
            at += n;
        }
        if ct::open(ok) {
            Ok(parts)
        } else {
            wipe(&mut parts);
            Err(Abort::Mac)
        }
    }

    /// Joins the messages of a step into the reply. From step 2 on, each message that is not empty goes as
    /// (body xor pad) and a tag, both from the seed of its two ends and for its place (3 step + sender): the tag is
    /// the MAC of the body, and the pad follows from the tag.
    fn send(&self, out: &mut [Vec<u8>; 3]) -> Vec<u8> {
        let mut reply = Vec::new();
        for to in 0..3 {
            #[cfg(feature = "cheat")]
            self.fault(to, &mut out[to]);
            if self.step >= 2 && !out[to].is_empty() {
                let (key, place) = (3 - to - self.party, 3 * self.step + self.party);
                let tag = self.link_tag(self.step, self.party, to, &out[to]);
                self.pad(key, place, &tag, &mut out[to]);
                out[to].extend_from_slice(&tag);
            }
            reply.extend_from_slice(&out[to]);
        }
        reply
    }

    /// The MAC of the link on the body of the message from sender to receiver at step, under a key of one use from
    /// the seed of its two ends for its place (3 step + sender). Before the body it reads a signer's digest of the
    /// dealing, and then, in a message that carries a final, the chain of that proof. So a copy of a signer that got
    /// another dealing tags and pads even an unchanged body anew, and two verifiers whose chains differ refuse each
    /// other's final (Mac): the tag compares their whole chains, where the last coins are only a hash of them.
    fn link_tag(&self, step: usize, sender: usize, receiver: usize, body: &[u8]) -> [u8; 32] {
        let one = self.one_use(3 - sender - receiver, b"nunatak/keygen-link", (3 * step + sender) as u32);
        let mut data = Vec::with_capacity(HELD + CHAIN + body.len());
        if signer(*self.job, sender) {
            data.extend_from_slice(&self.held[sender]);
        }
        if let Some(p) = final_of(*self.job, step, sender, receiver) {
            data.extend_from_slice(&self.work.chains[p]);
        }
        data.extend_from_slice(body);
        let out = hash::mac(&one, b"nunatak/keygen-link", &data);
        data.zeroize();
        out
    }

    /// Keeps the digest of the dealing that a signer puts at the head of its first body to the other signer.
    fn take_held(&mut self, from: usize, body: &[u8]) {
        if carries_held(*self.job, self.step - 1, from, self.party) {
            self.held[from].copy_from_slice(&body[..HELD]);
        }
    }

    /// A signer's digest of what it holds of the dealing (o^(1) for E1, o^(2) for E2): the digest, under a key of
    /// one use from the seed that it shares with D, of the label and the values. D can make it, and the other
    /// signer, which lacks that seed, can test no guess of the values against it.
    fn held_digest(&self, seed: usize, dealt: &[u32]) -> [u8; HELD] {
        let key = self.one_use(seed, b"nunatak/keygen-held", 0);
        let mut bytes = Vec::with_capacity(32 + packed(DEALT));
        bytes.extend_from_slice(b"nunatak/keygen-held");
        pack(dealt, &mut bytes);
        let out = hash::digest(&key, &bytes);
        bytes.zeroize();
        out
    }

    /// A party that lies, for tests: flips the low bit of byte at of its message to party to at step, before the
    /// pad and the MAC of the link, so that the false byte arrives under a valid MAC. The first 64 bytes of a
    /// signer's first body to the other signer are the exception: its MAC still reads the digest that it holds.
    #[cfg(feature = "cheat")]
    pub fn with_fault(mut self, step: usize, to: usize, at: usize) -> Keygen {
        self.lie = Some(Box::new([step, to, at]));
        self
    }

    /// A copy of this state, as a restored snapshot or a cloned process would make, for tests of what a copy sends
    /// when it goes on with other input.
    #[cfg(feature = "cheat")]
    pub fn copied(&self) -> Keygen {
        let w = &self.work;
        let work = Work {
            digits: [w.digits[0].to_vec(), w.digits[1].to_vec(), w.digits[2].to_vec()],
            dealt1: w.dealt1.to_vec(),
            dealt2: w.dealt2.to_vec(),
            d1: w.d1.to_vec(),
            finals: w.finals.clone(),
            chains: [w.chains[0].to_vec(), w.chains[1].to_vec(), w.chains[2].to_vec()],
            early: [w.early[0].to_vec(), w.early[1].to_vec(), w.early[2].to_vec()],
            #[cfg(test)]
            skew: w.skew,
        };
        let pieces = [self.pieces[0].to_vec(), self.pieces[1].to_vec(), self.pieces[2].to_vec()];
        Keygen {
            job: self.job.clone(),
            party: self.party,
            step: self.step,
            own: self.own.clone(),
            nonce: self.nonce,
            heard: [
                [self.heard[0][0].to_vec(), self.heard[0][1].to_vec(), self.heard[0][2].to_vec()],
                [self.heard[1][0].to_vec(), self.heard[1][1].to_vec(), self.heard[1][2].to_vec()],
            ],
            held: self.held.clone(),
            keys: self.keys.clone(),
            sid: self.sid,
            pieces,
            work,
            rho: self.rho,
            t: self.t.to_vec(),
            pk: self.pk.to_vec(),
            t0: self.t0.to_vec(),
            lie: self.lie.clone(),
        }
    }

    /// Applies the fault of [Keygen::with_fault], if it names this step and this message.
    #[cfg(feature = "cheat")]
    fn fault(&self, to: usize, message: &mut [u8]) {
        match self.lie.as_deref() {
            Some(&[step, whom, at]) if step == self.step && whom == to && at < message.len() => {
                message[at] ^= 1
            }
            _ => {}
        }
    }

    /// XORs a message's body with its pad: the stream of its two ends (the pair key key) for its place
    /// (3 step + sender) under the name SHA3-512(sid, tag), so that two different bodies never share a pad.
    fn pad(&self, key: usize, place: usize, tag: &[u8], body: &mut [u8]) {
        let mut name = Vec::with_capacity(64 + TAG);
        name.extend_from_slice(&self.sid);
        name.extend_from_slice(tag);
        let mut stream =
            hash::stream(&self.keys[key], &hash::sid(&name), b"nunatak/keygen-pad", place as u32);
        for i in 0..body.len() {
            body[i] ^= stream.byte();
        }
    }

    /// The stream of seed j for one purpose.
    fn seed(&self, j: usize, label: &[u8], number: u32) -> Stream {
        hash::stream(&self.keys[j], &self.sid, label, number)
    }

    /// A key of one use from seed j.
    fn one_use(&self, j: usize, label: &[u8], number: u32) -> Key {
        let mut key = [0u8; 32];
        self.seed(j, label, number).squeeze(&mut key);
        key
    }

    /// count values below q from seed j.
    fn uniform(&self, j: usize, label: &[u8], count: usize) -> Vec<u32> {
        let mut stream = self.seed(j, label, 0);
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push(draw::below_q(&mut stream));
        }
        out
    }

    /// x_J of each digit, from seed j.
    fn digits(&self, j: usize) -> Vec<u32> {
        let mut stream = self.seed(j, b"nunatak/keygen-digit", 0);
        let mut out = Vec::with_capacity(DIGITS);
        for _ in 0..DIGITS {
            out.push(draw::below(&mut stream, 3, 3));
        }
        out
    }

    /// The seed of the decapsulation key that this party uses with a higher-numbered peer.
    fn kem_seed(&self, peer: usize) -> [u8; 64] {
        let mut seed = [0u8; 64];
        own(&self.own, b"nunatak/keygen-kem", peer as u32).squeeze(&mut seed);
        seed
    }

    /// Step 0: one message to both others, the party's nonce and then an encapsulation key for each higher-numbered
    /// party, in increasing order. A broadcast goes in the party's own slot.
    fn hello(&mut self) -> [Vec<u8>; 3] {
        let mut out = empty();
        out[self.party].extend_from_slice(&self.nonce);
        for to in self.party + 1..3 {
            let mut seed = self.kem_seed(to);
            out[self.party].extend_from_slice(&ext::public_key(&seed));
            seed.zeroize();
        }
        self.heard[0][self.party] = out[self.party].to_vec();
        out
    }

    /// Step 1: one message to both others, a ciphertext for each lower-numbered party in increasing order, whose
    /// shared secret gives the pair key at step 2.
    fn encapsulate(&mut self, parts: &[Vec<u8>; 3]) -> Result<[Vec<u8>; 3], Abort> {
        for from in 0..3 {
            if from != self.party {
                self.heard[0][from] = parts[from].to_vec();
            }
        }
        let mut out = empty();
        let mut ok = true;
        for to in 0..self.party {
            let at = NONCE + (self.party - to - 1) * ext::EK_LEN;
            let ek = &parts[to][at..at + ext::EK_LEN];
            let mut coins = self.coins(to, ek);
            match ext::encapsulate(ek, &coins) {
                Some((ciphertext, key)) => {
                    out[self.party].extend_from_slice(&ciphertext);
                    self.keys[3 - self.party - to] = *key;
                }
                None => ok = false,
            }
            coins.zeroize();
        }
        self.heard[1][self.party] = out[self.party].to_vec();
        if ok { Ok(out) } else { Err(Abort::Malformed) }
    }

    /// The coins of the encapsulation to a lower-numbered peer: a hash of this party's own coins for that peer and
    /// the peer's encapsulation key, so that a seed that serves two runs gives other coins for another key.
    fn coins(&self, peer: usize, ek: &[u8]) -> [u8; 32] {
        let mut mine = [0u8; 32];
        own(&self.own, b"nunatak/keygen-coins", peer as u32).squeeze(&mut mine);
        let coins = hash::coins(&mine, ek);
        mine.zeroize();
        coins
    }

    /// Step 2, first part: the shared secrets of the ciphertexts from the higher-numbered parties, the session's name
    /// from all that rounds 0 and 1 broadcast, and the pair keys of the session.
    fn decapsulate(&mut self, parts: &[Vec<u8>; 3]) -> Result<(), Abort> {
        for from in 0..3 {
            if from != self.party {
                self.heard[1][from] = parts[from].to_vec();
            }
        }
        let mut ok = true;
        let at = self.party * ext::CT_LEN;
        for from in self.party + 1..3 {
            let mut seed = self.kem_seed(from);
            match ext::decapsulate(&seed, &parts[from][at..at + ext::CT_LEN]) {
                Some(key) => self.keys[3 - self.party - from] = *key,
                None => ok = false,
            }
            seed.zeroize();
        }
        self.sid = session(*self.job, &self.heard);
        for j in 0..3 {
            if j != self.party {
                self.keys[j] = pair_key(&self.keys[j], &self.sid);
            }
        }
        self.heard = [empty(), empty()];
        if ok { Ok(()) } else { Err(Abort::Malformed) }
    }

    /// Step 2 of generation: D deals and proves, E1 sends d_1 and proves, and E2 waits for both.
    fn start(&mut self, roles: Roles) -> Result<[Vec<u8>; 3], Abort> {
        if self.party == roles.dealer {
            self.deal(roles)
        } else if self.party == roles.first {
            self.first_signer(roles)
        } else {
            Ok(empty())
        }
    }

    /// D: o^(2) to E2 with the levels of its proof, and the chain of digests to E1. The body to E2 is made at its
    /// full length, so that no copy of o^(2) is freed unwiped.
    fn deal(&mut self, roles: Roles) -> Result<[Vec<u8>; 3], Abort> {
        let (a, b) = (roles.a(), roles.b());
        let xa = Zeroizing::new(self.digits(a));
        let xb = Zeroizing::new(self.digits(b));
        self.work.dealt1 = self.uniform(a, b"nunatak/keygen-dealt", DEALT);
        self.work.dealt2 = dealt(&xa, &xb, &self.work.dealt1);
        #[cfg(test)]
        skewed(self.work.skew, &mut self.work.dealt2);
        self.held[roles.first] = self.held_digest(a, &self.work.dealt1);
        self.held[roles.second] = self.held_digest(b, &self.work.dealt2);
        self.pieces[a] = self.uniform(a, b"nunatak/keygen-piece", COEFFS);
        self.pieces[b] = self.uniform(b, b"nunatak/keygen-piece", COEFFS);
        let u = Zeroizing::new(bits_first(&xa));
        let v = Zeroizing::new(bits_second(&xb));
        let mut body = Vec::with_capacity(length(*self.job, 2, self.party, roles.second));
        pack(&self.work.dealt2, &mut body);
        let proof = match self.prove(roles, 0, &u, &v, &body) {
            Ok(proof) => proof,
            Err(e) => {
                body.zeroize();
                return Err(e);
            }
        };
        body.extend_from_slice(&proof.levels);
        let mut out = empty();
        out[roles.first] = proof.digests.to_vec();
        out[roles.second] = body;
        Ok(out)
    }

    /// E1: its digest of the dealing and d_1 to E2 with the levels of its proof, and the chain of digests to D.
    fn first_signer(&mut self, roles: Roles) -> Result<[Vec<u8>; 3], Abort> {
        let (a, c) = (roles.a(), roles.c());
        self.work.digits[a] = self.digits(a);
        self.work.digits[c] = self.digits(c);
        self.work.dealt1 = self.uniform(a, b"nunatak/keygen-dealt", DEALT);
        self.held[self.party] = self.held_digest(a, &self.work.dealt1);
        self.pieces[a] = self.uniform(a, b"nunatak/keygen-piece", COEFFS);
        let u = Zeroizing::new(dealt_factors(&self.work.dealt1));
        let v = Zeroizing::new(digit_factors(&self.work.digits[c]));
        self.work.d1 = signer_values(&u, &v, &self.pieces[a]);
        #[cfg(test)]
        skewed(self.work.skew, &mut self.work.d1);
        let mut body = Vec::with_capacity(length(*self.job, 2, self.party, roles.second));
        body.extend_from_slice(&self.held[self.party]);
        pack(&self.work.d1, &mut body);
        let proof = match self.prove(roles, 1, &u, &v, &body[HELD..]) {
            Ok(proof) => proof,
            Err(e) => {
                body.zeroize();
                return Err(e);
            }
        };
        body.extend_from_slice(&proof.levels);
        let mut out = empty();
        out[roles.dealer] = proof.digests.to_vec();
        out[roles.second] = body;
        Ok(out)
    }

    /// Step 3: D and E1 give their final values as first verifiers of E1's and D's proofs; E2 checks both proofs
    /// as their second verifier, puts s_C, and sends d_2 with its proof.
    fn answer(&mut self, roles: Roles, parts: &[Vec<u8>; 3]) -> Result<[Vec<u8>; 3], Abort> {
        let mut out = empty();
        if self.party == roles.dealer {
            let u = Zeroizing::new(dealt_factors(&self.work.dealt1));
            let l1 = Zeroizing::new(negated(&self.pieces[roles.a()]));
            self.verify_first(roles, 1, &u, &l1, &parts[roles.first])?;
            out[roles.second] = self.final_bytes(1);
        } else if self.party == roles.first {
            let u = Zeroizing::new(bits_first(&self.work.digits[roles.a()]));
            let l1 = Zeroizing::new(negated(&self.work.dealt1));
            self.verify_first(roles, 0, &u, &l1, &parts[roles.dealer])?;
            out[roles.second] = self.final_bytes(0);
        } else {
            out = self.second_signer(roles, parts)?;
        }
        Ok(out)
    }

    /// E2 at step 3: its digest of the dealing, d_2 and the levels of its proof, and its final of proof 0, to E1.
    fn second_signer(&mut self, roles: Roles, parts: &[Vec<u8>; 3]) -> Result<[Vec<u8>; 3], Abort> {
        let (b, c) = (roles.b(), roles.c());
        let (from_d, from_e1) = (&parts[roles.dealer], &parts[roles.first][HELD..]);
        let dealt2 = Zeroizing::new(unpack(&from_d[..packed(DEALT)], DEALT)?);
        let d1 = Zeroizing::new(unpack(&from_e1[..packed(COEFFS)], COEFFS)?);
        self.held[self.party] = self.held_digest(b, &dealt2);
        let xc = Zeroizing::new(self.digits(c));
        let xb = Zeroizing::new(self.digits(b));
        let bits = Zeroizing::new(bits_second(&xb));
        let l2 = Zeroizing::new(negated(&dealt2));
        self.verify_second(roles, 0, &bits, &l2, from_d, packed(DEALT))?;
        let v = Zeroizing::new(digit_factors(&xc));
        let l2 = Zeroizing::new(negated(&d1));
        self.verify_second(roles, 1, &v, &l2, from_e1, packed(COEFFS))?;
        self.pieces[b] = self.uniform(b, b"nunatak/keygen-piece", COEFFS);
        let u = Zeroizing::new(dealt_factors(&dealt2));
        #[allow(unused_mut)]
        let mut d2 = Zeroizing::new(signer_values(&u, &v, &self.pieces[b]));
        #[cfg(test)]
        skewed(self.work.skew, &mut d2);
        self.pieces[c] = third_piece(&d1, &d2, &xc);
        let mut body = Vec::with_capacity(length(*self.job, 3, self.party, roles.first));
        body.extend_from_slice(&self.held[self.party]);
        pack(&d2, &mut body);
        let proof = match self.prove(roles, 2, &u, &v, &body[HELD..]) {
            Ok(proof) => proof,
            Err(e) => {
                body.zeroize();
                return Err(e);
            }
        };
        body.extend_from_slice(&proof.levels);
        body.extend_from_slice(&Zeroizing::new(self.final_bytes(0)));
        let mut out = empty();
        out[roles.dealer] = joined(&proof.digests, &Zeroizing::new(self.final_bytes(1)));
        out[roles.first] = body;
        Ok(out)
    }

    /// Step 4: D tests E1's proof and gives its final values on E2's; E1 tests D's proof, checks E2's as its second
    /// verifier and puts s_C (E2's body starts with its digest of the dealing); E2 tests D's proof (proof 0), then
    /// E1's (proof 1).
    fn settle(&mut self, roles: Roles, parts: &[Vec<u8>; 3]) -> Result<[Vec<u8>; 3], Abort> {
        let mut out = empty();
        let from_e2 = &parts[roles.second];
        if self.party == roles.dealer {
            self.agree(1, &from_e2[CHAIN..])?;
            let u = Zeroizing::new(dealt_factors(&self.work.dealt2));
            let l1 = Zeroizing::new(negated(&self.pieces[roles.b()]));
            self.verify_first(roles, 2, &u, &l1, &from_e2[..CHAIN])?;
            out[roles.first] = self.final_bytes(2);
        } else if self.party == roles.first {
            let (body, n) = (&from_e2[HELD..], packed(COEFFS) + levels_len(2));
            self.agree(0, &body[n..])?;
            let d2 = Zeroizing::new(unpack(&body[..packed(COEFFS)], COEFFS)?);
            let v = Zeroizing::new(digit_factors(&self.work.digits[roles.c()]));
            let l2 = Zeroizing::new(negated(&d2));
            self.verify_second(roles, 2, &v, &l2, &body[..n], packed(COEFFS))?;
            self.pieces[roles.c()] = third_piece(&self.work.d1, &d2, &self.work.digits[roles.c()]);
            out[roles.dealer] = self.final_bytes(2);
        } else {
            self.agree(0, &parts[roles.first])?;
            self.agree(1, &parts[roles.dealer])?;
        }
        Ok(out)
    }

    /// Step 5, first part: D and E1 test E2's proof, and all drop the values of the check.
    fn close(&mut self, roles: Roles, parts: &[Vec<u8>; 3]) -> Result<(), Abort> {
        if self.party == roles.dealer {
            self.agree(2, &parts[roles.first])?;
        } else if self.party == roles.first {
            self.agree(2, &parts[roles.dealer])?;
        }
        for i in 0..3 {
            self.work.digits[i].zeroize();
        }
        self.work.dealt1.zeroize();
        self.work.dealt2.zeroize();
        self.work.d1.zeroize();
        Ok(())
    }

    /// The salt of the chain of proof p, from the seed of its prover and second verifier. A signer's salt also reads
    /// its digest of the dealing: the first 32 bytes of the digest of it under the key of one use. E2's salt reads
    /// nothing that E1 sends: else copies of E2 that a corrupt E1 fed other messages would send it other levels of
    /// proof 2 under one stream of the seed that E2 shares with D.
    fn salt(&self, prover: usize, second: usize, p: usize) -> Key {
        let one = self.one_use(3 - prover - second, b"nunatak/keygen-salt", p as u32);
        if !signer(*self.job, prover) {
            return one;
        }
        let mut salt = [0u8; 32];
        salt.copy_from_slice(&hash::digest(&one, &self.held[prover])[..32]);
        salt
    }

    /// The stream that the prover of proof p shares with one verifier.
    fn proof_stream(&self, prover: usize, verifier: usize, p: usize) -> Stream {
        self.seed(3 - prover - verifier, b"nunatak/keygen-proof", p as u32)
    }

    /// The prover of proof p, by Fiat-Shamir: the digests of its chain (for the first verifier) and its level
    /// messages (for the second).
    fn prove(
        &self,
        roles: Roles,
        p: usize,
        u: &[u32],
        v: &[u32],
        statement: &[u8],
    ) -> Result<Messages, Abort> {
        let (prover, first, second) = parties(roles, p);
        let salt = self.salt(prover, second, p);
        let mut with_first = self.proof_stream(prover, first, p);
        let mut with_second = self.proof_stream(prover, second, p);
        let mut chain = start_chain(&self.sid, p, &salt, statement);
        let mut state = Prover::<F>::new(&shape(p), u, v)?;
        let mut levels = Vec::with_capacity(levels_len(p));
        let mut ok = true;
        for level in 0..LEVELS {
            match state.level(coin(&self.sid, &chain, level), &mut with_first, &mut with_second) {
                Ok(mut bytes) => {
                    chain.extend_from_slice(&named_digest(&salt, &self.sid, p, level + 1, &bytes));
                    levels.extend_from_slice(&bytes);
                    bytes.zeroize();
                }
                Err(_) => ok = false,
            }
        }
        let messages = Messages { digests: chain, levels };
        if ok { Ok(messages) } else { Err(Abort::Order) }
    }

    /// This party as first verifier of proof p: its final values from the prover's chain of digests.
    fn verify_first(
        &mut self,
        roles: Roles,
        p: usize,
        u: &[u32],
        l1: &[u32],
        digests: &[u8],
    ) -> Result<(), Abort> {
        let (prover, _, _) = parties(roles, p);
        let mut with_prover = self.proof_stream(prover, self.party, p);
        let mut state = First::<F>::new(&shape(p), u, l1)?;
        let mut chain = Vec::with_capacity(CHAIN);
        let mut ok = true;
        for level in 0..LEVELS {
            chain.extend_from_slice(&digests[DIGEST * level..DIGEST * (level + 1)]);
            ok &= state.level(coin(&self.sid, &chain, level), &mut with_prover).is_ok();
        }
        if !ok {
            return Err(Abort::Proof);
        }
        chain.extend_from_slice(&digests[DIGEST * LEVELS..]);
        let last = last_coin(&self.sid, &chain);
        let (a, z) = state.finish(last)?;
        self.work.finals[p] = [a, z, last];
        self.work.chains[p] = chain;
        Ok(())
    }

    /// This party as second verifier of proof p: its final values from the prover's message, which holds the
    /// statement's bytes (the first statement_len), then the levels.
    fn verify_second(
        &mut self,
        roles: Roles,
        p: usize,
        v: &[u32],
        l2: &[u32],
        message: &[u8],
        statement_len: usize,
    ) -> Result<(), Abort> {
        let (prover, _, _) = parties(roles, p);
        let salt = self.salt(prover, self.party, p);
        let mut chain = start_chain(&self.sid, p, &salt, &message[..statement_len]);
        let mut with_prover = self.proof_stream(prover, self.party, p);
        let mut state = Second::<F>::new(&shape(p), v, l2)?;
        let sizes = level_sizes(p);
        let mut at = statement_len;
        let mut ok = true;
        for level in 0..LEVELS {
            let part = &message[at..at + sizes[level]];
            ok &= state.level(coin(&self.sid, &chain, level), part, &mut with_prover).is_ok();
            chain.extend_from_slice(&named_digest(&salt, &self.sid, p, level + 1, part));
            at += sizes[level];
        }
        if !ok {
            chain.zeroize();
            return Err(Abort::Malformed);
        }
        let last = last_coin(&self.sid, &chain);
        let (a, z) = state.finish(last)?;
        self.work.finals[p] = [a, z, last];
        self.work.chains[p] = chain;
        Ok(())
    }

    /// The bytes of this party's final values for proof p.
    fn final_bytes(&self, p: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(FINAL);
        let mut buffer = [0u8; F::BYTES];
        for i in 0..3 {
            self.work.finals[p][i].to_bytes(&mut buffer);
            out.extend_from_slice(&buffer);
        }
        out
    }

    /// The swap of proof p: the other verifier's final values must hold the same last coin, and the product of the
    /// two factors must equal the sum of the two shares.
    fn agree(&self, p: usize, theirs: &[u8]) -> Result<(), Abort> {
        if theirs.len() != FINAL {
            return Err(Abort::Malformed);
        }
        let (a, z, last) = match (
            F::from_bytes(&theirs[..F::BYTES]),
            F::from_bytes(&theirs[F::BYTES..2 * F::BYTES]),
            F::from_bytes(&theirs[2 * F::BYTES..]),
        ) {
            (Some(a), Some(z), Some(last)) => (a, z, last),
            _ => return Err(Abort::Malformed),
        };
        let mine = self.work.finals[p];
        if ct::open(last) != ct::open(mine[2]) {
            return Err(Abort::Proof);
        }
        accept(mine[0], a, mine[1], z)
    }

    /// Piece j of rho, from seed j.
    fn rho_piece(&self, j: usize) -> [u8; 32] {
        self.one_use(j, b"nunatak/keygen-rho", 0)
    }

    /// The keyed hash of piece j of rho (what = 0) or t (what = 1): a MAC under a key of one use from seed j + 1,
    /// which party j and the hash's sender j + 2 hold, and the value's sender j + 1 lacks.
    fn opening_tag(&self, j: usize, what: u32, piece: &[u8]) -> [u8; 32] {
        let key = self.one_use((j + 1) % 3, b"nunatak/keygen-open", 2 * j as u32 + what);
        hash::mac(&key, b"nunatak/keygen-open", piece)
    }

    /// The message on piece j to party j: the piece from party j + 1, its keyed hash from party j + 2.
    fn opening(&self, j: usize, what: u32, piece: &[u8]) -> Vec<u8> {
        if self.party == (j + 1) % 3 { piece.to_vec() } else { self.opening_tag(j, what, piece).to_vec() }
    }

    /// The pieces of rho that this party holds, to the two others. A signer sends them at step 5, once all its
    /// tests have passed, so they are its word to D that the check passed; D sends its own at step 6, after both.
    fn rho_openings(&self) -> [Vec<u8>; 3] {
        let mut out = empty();
        for j in 0..3 {
            if j != self.party {
                out[j] = self.opening(j, 0, &self.rho_piece(j));
            }
        }
        out
    }

    /// The missing piece of rho, checked against its keyed hash, and rho.
    fn take_rho(&mut self, value: &[u8], tag: &[u8]) -> Result<(), Abort> {
        let me = self.party;
        if !ct::open(same(&self.opening_tag(me, 0, value), tag)) {
            return Err(Abort::Key);
        }
        let (first, second) = (self.rho_piece((me + 1) % 3), self.rho_piece((me + 2) % 3));
        for i in 0..32 {
            self.rho[i] = value[i] ^ first[i] ^ second[i];
        }
        ct::open_slice(&self.rho);
        Ok(())
    }

    /// Step 6: D holds both signers' word that the check passed, takes rho, and opens its pieces of rho and t.
    /// Each signer keeps the other's opening of rho until D's arrives.
    fn dealer_opens(&mut self, roles: Roles, parts: &[Vec<u8>; 3]) -> Result<[Vec<u8>; 3], Abort> {
        let me = self.party;
        if me != roles.dealer {
            let other = 3 - roles.dealer - me;
            self.work.early[other] = parts[other].to_vec();
            return Ok(empty());
        }
        self.take_rho(&parts[(me + 1) % 3], &parts[(me + 2) % 3])?;
        let mut rho = self.rho_openings();
        let mut t = self.t_openings();
        let mut out = empty();
        for j in 0..3 {
            out[j] = joined(&rho[j], &t[j]);
        }
        wipe(&mut rho);
        wipe(&mut t);
        Ok(out)
    }

    /// Step 7: each signer takes rho from D's opening and the other signer's, keeps D's opening of t, and opens
    /// its pieces of t.
    fn signers_open(&mut self, roles: Roles, parts: &[Vec<u8>; 3]) -> Result<[Vec<u8>; 3], Abort> {
        let (me, d) = (self.party, roles.dealer);
        if me == d {
            return Ok(empty());
        }
        let mut rho = empty();
        rho[d] = parts[d][..TAG].to_vec();
        rho[3 - d - me] = self.work.early[3 - d - me].to_vec();
        let taken = self.take_rho(&rho[(me + 1) % 3], &rho[(me + 2) % 3]);
        wipe(&mut rho);
        taken?;
        self.work.early[d] = parts[d][TAG..].to_vec();
        Ok(self.t_openings())
    }

    /// Step 8: the missing piece of t, from the signers' openings for D, and from D's (kept at step 7) and the
    /// other signer's for a signer.
    fn last_piece(&mut self, roles: Roles, parts: &[Vec<u8>; 3]) -> Result<(), Abort> {
        let (me, d) = (self.party, roles.dealer);
        let mut t = empty();
        for j in 0..3 {
            if j == d && me != d {
                t[j] = self.work.early[d].to_vec();
            } else if j != me {
                t[j] = parts[j].to_vec();
            }
        }
        let taken = self.take_t(&t[(me + 1) % 3], &t[(me + 2) % 3]);
        wipe(&mut t);
        taken
    }

    /// The pieces t_J = A s1_J + s2_J that this party holds, to the two others; it keeps their sum.
    fn t_openings(&mut self) -> [Vec<u8>; 3] {
        let a = expand_a(Set::MlDsa65, &self.rho);
        let mut sum = Vec::new();
        let mut out = empty();
        for j in 0..3 {
            if j != self.party {
                let mut piece = public_piece(&a, &self.pieces[j]);
                if sum.is_empty() {
                    sum = piece.to_vec();
                } else {
                    for i in 0..S2_LEN {
                        sum[i] = add(sum[i], piece[i]);
                    }
                }
                let mut bytes = Vec::with_capacity(packed(S2_LEN));
                pack(&piece, &mut bytes);
                out[j] = self.opening(j, 1, &bytes);
                piece.zeroize();
                bytes.zeroize();
            }
        }
        self.t.zeroize();
        self.t = sum;
        out
    }

    /// The missing piece of t, checked against its keyed hash, then t, pk and t0. In an import, pk and t0 must be
    /// those that the dealer gave (Key): so A s1 + s2 of the pieces' sum gives pk's t, though nothing here shows that
    /// the sum is short, which the parties take on the dealer's word.
    fn take_t(&mut self, value: &[u8], tag: &[u8]) -> Result<(), Abort> {
        if !ct::open(same(&self.opening_tag(self.party, 1, value), tag)) {
            return Err(Abort::Key);
        }
        let mut piece = unpack(value, S2_LEN)?;
        for i in 0..S2_LEN {
            self.t[i] = add(self.t[i], piece[i]);
        }
        piece.zeroize();
        let (mut pk, mut t0) = split_public(&self.rho, &self.t);
        if *self.job == Job::Import && !ct::open(same(&pk, &self.pk) & same_values(&t0, &self.t0)) {
            // These two are parts of a false t, which reads the pieces that the party holds.
            pk.zeroize();
            t0.zeroize();
            return Err(Abort::Key);
        }
        self.pk = pk;
        self.t0 = t0;
        Ok(())
    }

    /// The last round's messages: to each party, the echo and the seal of its missing piece.
    fn echo(&self) -> [Vec<u8>; 3] {
        let mut out = empty();
        for j in 0..3 {
            if j != self.party {
                out[j] = joined(&self.echo_tag(self.party, j), &self.seal_of(j));
            }
        }
        out
    }

    /// The salt of the seal of piece j, from seed j.
    fn salt_of(&self, j: usize) -> [u8; 32] {
        self.one_use(j, b"nunatak/keygen-seal", 0)
    }

    /// The seal of piece j, which this party holds.
    fn seal_of(&self, j: usize) -> [u8; SEAL] {
        let s = &self.pieces[j];
        sealed(&self.salt_of(j), &s[..S1_LEN], &s[S1_LEN..])
    }

    /// The echo from party i to party j: the digest, under a key of one use from their pair key and the sender's
    /// number, of the label, sid, rho, t and the piece that both hold.
    fn echo_tag(&self, i: usize, j: usize) -> [u8; ECHO] {
        let key = self.one_use(3 - i - j, b"nunatak/keygen-echo", i as u32);
        let mut data = Vec::with_capacity(32 + 64 + 32 + packed(S2_LEN) + packed(COEFFS));
        data.extend_from_slice(b"nunatak/keygen-echo");
        data.extend_from_slice(&self.sid);
        data.extend_from_slice(&self.rho);
        pack(&self.t, &mut data);
        pack(&self.pieces[3 - i - j], &mut data);
        let out = hash::digest(&key, &data);
        data.zeroize();
        out
    }
}

impl Bound {
    /// Round 2: takes the replies of round 1 of the two other parties, in increasing order of party. The call is the
    /// caller's word that it checked the authentication of each whole reply under its sender's identity key, of the
    /// keys on which it started the party. Malformed for another length, and Order unless each head holds the label,
    /// its sender's number and this party's own digest of the run.
    pub fn checked(self, first: &[u8], second: &[u8]) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(98304, {
            let (lower, higher) = others(self.state.party);
            self.names_this_run(lower, first)?;
            self.names_this_run(higher, second)?;
            let mut input = Vec::new();
            input.push(2u8);
            input.extend_from_slice(&first[HEAD..]);
            input.extend_from_slice(&second[HEAD..]);
            self.state.advance(&input)
        })
    }

    /// The test of the reply of round 1 from one other party.
    fn names_this_run(&self, from: usize, message: &[u8]) -> Result<(), Abort> {
        if message.len() != HEAD + length(*self.state.job, 1, from, self.state.party) {
            return Err(Abort::Malformed);
        }
        if ct::open(same(&message[..HEAD], &head(from, &self.digest))) { Ok(()) } else { Err(Abort::Order) }
    }

    /// A copy of this state, as [Keygen::copied] makes one.
    #[cfg(feature = "cheat")]
    pub fn copied(&self) -> Bound {
        Bound { state: self.state.copied(), digest: self.digest }
    }
}

/// The two other parties, in increasing order.
fn others(party: usize) -> (usize, usize) {
    match party {
        0 => (1, 2),
        1 => (0, 2),
        _ => (0, 1),
    }
}

/// True if no identity key is empty and no two are equal, since one holder of two numbers would hold all pieces.
fn distinct(keys: &[Vec<u8>; 3]) -> bool {
    let mut ok = true;
    for i in 0..3 {
        ok &= !keys[i].is_empty() & !same(&keys[i], &keys[(i + 1) % 3]);
    }
    ok
}

/// The digest of a run as one party sees it after round 0: SHA3-512 of the label, the roles (0 for an import), the
/// three identity keys, each after its length, and the three broadcasts of round 0. The party's own broadcast is the
/// one that it kept, so a relay cannot hand it another.
fn run_digest(job: Job, keys: &[Vec<u8>; 3], heard: &[Vec<u8>; 3]) -> [u8; RUN] {
    let mut data = Vec::new();
    data.extend_from_slice(b"nunatak/keygen-run");
    match job {
        Job::Generate(roles) => data.push(roles.byte()),
        Job::Import => data.push(0),
    }
    for i in 0..3 {
        data.extend_from_slice(&(keys[i].len() as u64).to_le_bytes());
        data.extend_from_slice(&keys[i]);
    }
    for i in 0..3 {
        data.extend_from_slice(&heard[i]);
    }
    hash::sid(&data)
}

/// The head of a party's reply of round 1. A reply sent back to its sender fails even under a MAC key that both ends
/// hold: lengths differ by sender, and the sender's number keeps this true apart from them.
fn head(party: usize, digest: &[u8; RUN]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"nunatak/keygen-bound");
    out.push(party as u8);
    out.extend_from_slice(digest);
    out
}

/// The seal of a piece: the digest under its salt of the label, then the piece, s1 then s2 at 23 bits each. It has
/// 64 bytes, so that a holder of the salt cannot find two pieces with one seal. The salt comes from the piece's pair
/// key and stays beside the piece, so the party that lacks the piece can compare seals but not make one. Malformed
/// unless s1 has S1_LEN values and s2 S2_LEN, each below q, since only such pieces have one encoding each.
pub fn seal(salt: &[u8; 32], s1: &[u32], s2: &[u32]) -> Result<[u8; SEAL], Abort> {
    ct::wiped!(16384, {
        if s1.len() != S1_LEN || s2.len() != S2_LEN || !below_q(s1) || !below_q(s2) {
            return Err(Abort::Malformed);
        }
        Ok(sealed(salt, s1, s2))
    })
}

/// True if each value lies below q, with no early exit on the values.
fn below_q(values: &[u32]) -> bool {
    let mut above = 0u32;
    for i in 0..values.len() {
        // The high bit of v itself catches a v of 2^31 + q or more, where Q - 1 - v wraps back below 2^31.
        above |= ((Q - 1).wrapping_sub(values[i]) | values[i]) >> 31;
    }
    ct::open(above) == 0
}

/// The seal of a piece of the right lengths and range, as [seal] gives it.
fn sealed(salt: &[u8; 32], s1: &[u32], s2: &[u32]) -> [u8; SEAL] {
    let mut bytes = Vec::with_capacity(32 + packed(COEFFS));
    bytes.extend_from_slice(b"nunatak/keygen-seal");
    pack(s1, &mut bytes);
    pack(s2, &mut bytes);
    let out = hash::digest(salt, &bytes);
    bytes.zeroize();
    out
}

/// sid, SHA3-512 of the request: the task, the roles (0 for an import), the three broadcasts of round 0 (nonces and
/// encapsulation keys) and the three of round 1 (ciphertexts), each in increasing order of party. So every pair key
/// of the run enters every stream of every seed.
fn session(job: Job, heard: &[[Vec<u8>; 3]; 2]) -> Sid {
    let mut request = Vec::new();
    request.extend_from_slice(b"nunatak/keygen");
    match job {
        Job::Generate(roles) => request.push(roles.byte()),
        Job::Import => request.push(0),
    }
    for round in 0..2 {
        for i in 0..3 {
            request.extend_from_slice(&heard[round][i]);
        }
    }
    hash::sid(&request)
}

/// For unit tests: raises the first value of a statement by one if skew is set.
#[cfg(test)]
fn skewed(skew: bool, values: &mut [u32]) {
    if skew {
        values[0] = add(values[0], 1);
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn below_q_refuses_every_value_of_q_or_more() {
        assert!(below_q(&[0, 1, Q - 1]));
        for v in [Q, Q + 1, 1 << 31, (1u32 << 31) + Q, u32::MAX] {
            assert!(!below_q(&[v]), "{v}");
        }
    }

    use super::*;

    /// The states of a generation in roles (0, 1, 2) from fixed seeds through advance and relay alone, with no heads
    /// in round 1, at step stop, and their inputs for it. Party 2 starts at clock; party cheat, if any, proves a
    /// false statement that it hashed and proved as sent; flip, if any, is (step, party, byte): the network flips
    /// that byte of the party's input then.
    fn at_step(
        stop: usize,
        clock: u64,
        cheat: Option<usize>,
        flip: Option<(usize, usize, usize)>,
    ) -> Result<(Vec<Keygen>, Vec<Vec<u8>>), Abort> {
        let roles = Roles::new(0, 1, 2).unwrap();
        let job = Job::Generate(roles);
        let mut states = Vec::new();
        for i in 0..3 {
            let clock = if i == 2 { clock } else { 0 };
            let mut state = Keygen::new(i, roles, &[i as u8 + 40; 32], clock).unwrap();
            state.work.skew = cheat == Some(i);
            states.push(state);
        }
        let mut inputs = vec![Vec::new(); 3];
        for step in 0..stop {
            if let Some((at, party, byte)) = flip
                && at == step
            {
                inputs[party][byte] ^= 1;
            }
            let mut next = Vec::new();
            let mut replies = Vec::new();
            for (i, state) in states.into_iter().enumerate() {
                let (state, reply) = state.advance(&inputs[i])?;
                next.push(state);
                replies.push(reply);
            }
            inputs = relay(job, step, &replies)?;
            states = next;
        }
        Ok((states, inputs))
    }

    /// The states of an honest generation at step stop, as in [at_step].
    fn honest(stop: usize) -> (Vec<Keygen>, Vec<Vec<u8>>) {
        at_step(stop, 0, None, None).unwrap()
    }

    /// A whole run of generation, as in [at_step].
    fn run(cheat: Option<usize>) -> Result<Vec<Share>, Abort> {
        let (states, inputs) = at_step(9, 0, cheat, None)?;
        let mut shares = Vec::new();
        for (i, state) in states.into_iter().enumerate() {
            shares.push(state.finish(&inputs[i])?);
        }
        Ok(shares)
    }

    /// On the library as it ships, round 2 refuses a head with another digest (Order) and takes the true one, and
    /// round refuses a state at step 2, which no public call gives (Order).
    #[test]
    fn round_two_runs_through_checked_on_the_digest_of_the_run() {
        let keys = [b"a".to_vec(), b"b".to_vec(), b"c".to_vec()];
        let play = |flip: u8| {
            let (states, inputs) = honest(1);
            let (mut bound, mut replies) = (Vec::new(), Vec::new());
            for (i, state) in states.into_iter().enumerate() {
                let (state, reply) = state.bind(&keys, &inputs[i]).unwrap();
                bound.push(state);
                replies.push(reply);
            }
            replies[2][HEAD - 1] ^= flip;
            bound.remove(0).checked(&replies[1], &replies[2]).err()
        };
        assert_eq!(play(0), None, "the twin passes");
        assert_eq!(play(1), Some(Abort::Order));
        let ((mut states, inputs), (mut twins, _)) = (honest(2), honest(2));
        assert!(twins.remove(0).advance(&inputs[0]).is_ok(), "the input is that of step 2");
        assert_eq!(states.remove(0).round(&inputs[0]).err(), Some(Abort::Order));
    }

    /// D with a false o^(2), E1 with a false d_1 and E2 with a false d_2, each hashed and proved as sent, so that the
    /// chain of coins agrees and only the relation is false: the proof refuses each, and the twin passes.
    #[test]
    fn a_consistent_false_statement_is_caught_by_the_relations() {
        assert!(run(None).is_ok(), "the twin passes");
        for cheat in 0..3 {
            assert_eq!(run(Some(cheat)).err(), Some(Abort::Proof), "the false statement is party {cheat}'s");
        }
    }

    /// Party 2 started again from its seed with another clock names another session, so every pad of every link
    /// differs; at the same clock, all is the same.
    #[test]
    fn a_later_clock_gives_a_new_session_and_new_pads() {
        let runs = [at_step(3, 5, None, None), at_step(3, 5, None, None), at_step(3, 6, None, None)];
        let [a, b, c] = runs.map(|run| run.unwrap().0);
        for i in 0..3 {
            assert_eq!(a[i].sid, b[i].sid, "party {i} at the same clock");
            assert_ne!(a[i].sid, c[i].sid, "party {i} at another clock");
            for key in 0..3 {
                if key != i {
                    let (mut pa, mut pb, mut pc) = ([0u8; 64], [0u8; 64], [0u8; 64]);
                    a[i].pad(key, 9, &[1; TAG], &mut pa);
                    b[i].pad(key, 9, &[1; TAG], &mut pb);
                    c[i].pad(key, 9, &[1; TAG], &mut pc);
                    assert_eq!(pa, pb, "party {i}, key {key}, at the same clock");
                    assert_ne!(pa, pc, "party {i}, key {key}, at another clock");
                }
            }
        }
    }

    /// An import hedges its nonce with the clock as generation does.
    #[test]
    fn an_import_hedges_its_nonce_with_the_clock() {
        let (mut pk, mut sk) = (vec![0u8; PK_LEN], vec![0u8; Set::MlDsa65.sk_len()]);
        assert!(mldsa::sign::keygen(Set::MlDsa65, &[5; 32], &mut pk, &mut sk));
        let dealt = split(&sk, &[1; 32], &[vec![1], vec![2], vec![3]]).unwrap();
        let nonce = |clock: u64| Keygen::import(0, &dealt[0], &[9; 32], clock).unwrap().nonce;
        assert_eq!(nonce(1), nonce(1), "the twin: one clock, one nonce");
        assert_ne!(nonce(1), nonce(2));
    }

    /// sid reads every encapsulation key and ciphertext that rounds 0 and 1 broadcast, and not only the nonces:
    /// party 0 shown another key or ciphertext of the link between 1 and 2, which it does not use, names another
    /// session; shown the same bytes, the same one.
    #[test]
    fn the_session_reads_every_key_and_ciphertext() {
        let sid = |flip| at_step(3, 0, None, flip).unwrap().0.remove(0).sid;
        let first = sid(None);
        assert_eq!(sid(None), first, "the twin");
        // Party 0's input of round 1: the number, then n_1 and the key of party 1 for party 2, then n_2.
        assert_ne!(sid(Some((1, 0, 1 + NONCE + 10))), first, "another key of the link between 1 and 2");
        assert_ne!(sid(Some((1, 0, 1 + NONCE + ext::EK_LEN))), first, "another n_2");
        // Party 0's input of round 2: the number, party 1's ciphertext for 0, then party 2's for 0 and for 1.
        assert_ne!(sid(Some((2, 0, 1 + 2 * ext::CT_LEN + 10))), first, "another ciphertext from 2 to 1");
    }

    /// The pad of a link follows the tag of its body, so one link and place under one session give two bodies two
    /// pads, and one body the same pad.
    #[test]
    fn two_bodies_on_one_link_and_place_go_under_two_pads() {
        let state = honest(3).0.remove(0);
        let (first, second) = ([3u8; 100], [4u8; 100]);
        let pads = |body: &[u8; 100]| {
            let mut padded = *body;
            state.pad(1, 12, &state.link_tag(4, 0, 2, body), &mut padded);
            let mut pad = [0u8; 100];
            for i in 0..100 {
                pad[i] = padded[i] ^ body[i];
            }
            pad
        };
        assert_eq!(pads(&first), pads(&first));
        assert_ne!(pads(&first), pads(&second));
    }

    /// A signer's MAC reads its digest of the dealing: one body under another digest gets another tag, and so
    /// another pad; D's MAC reads none. Openings (E1 to D at step 5, D to E1 at step 6) carry no final.
    #[test]
    fn a_signers_tag_reads_its_digest_of_the_dealing() {
        let mut state = honest(3).0.remove(1);
        let body = [7u8; 50];
        let (signer, dealer) = (state.link_tag(5, 1, 0, &body), state.link_tag(6, 0, 1, &body));
        assert_eq!(state.link_tag(5, 1, 0, &body), signer, "the twin");
        state.held[1][0] ^= 1;
        state.held[0][0] ^= 1;
        assert_ne!(state.link_tag(5, 1, 0, &body), signer);
        assert_eq!(state.link_tag(6, 0, 1, &body), dealer);
    }

    /// The MAC of a message that carries a final reads the chain of that proof, and that of any other message reads
    /// none: E1's tag on its final of proof 0 (to E2 at step 3) follows the chain of proof 0 alone, its tag on its
    /// final of proof 2 (to D at step 4) that of proof 2 alone, and its tag on an opening (to D at step 5) neither.
    #[test]
    fn the_tag_of_a_final_reads_the_chain_of_its_proof() {
        let mut state = honest(5).0.remove(1);
        let body = [7u8; FINAL];
        let tags =
            |s: &Keygen| [s.link_tag(3, 1, 2, &body), s.link_tag(4, 1, 0, &body), s.link_tag(5, 1, 0, &body)];
        let first = tags(&state);
        assert_eq!(tags(&state), first, "the twin");
        state.work.chains[0][0] ^= 1;
        let second = tags(&state);
        assert_ne!(second[0], first[0], "another chain of proof 0");
        assert_eq!(second[1..], first[1..]);
        state.work.chains[2][DIGEST] ^= 1;
        let third = tags(&state);
        assert_eq!(third[0], second[0]);
        assert_ne!(third[1], second[1], "another chain of proof 2");
        assert_eq!(third[2], first[2], "an opening reads no chain");
    }

    /// Copies of E2 at step 3 that a corrupt E1 feeds another digest of the dealing, another d_1 or another level of
    /// proof 1, each sealed anew as E1 would, send E1 the same bytes as E2 fed E1's true message: d_2, the levels of
    /// proof 2 and the rest read nothing that E1 sends. Their messages to D differ, since E2's final of proof 1
    /// follows what it heard.
    #[test]
    fn copies_of_the_second_signer_fed_other_messages_by_the_first_send_it_the_same() {
        let job = Job::Generate(Roles::new(0, 1, 2).unwrap());
        let inputs = honest(3).1;
        let sent = honest(3).0.remove(2).round(&inputs[2]).unwrap().1;
        let to = |reply: &[u8], to: usize| reply[offset(job, 3, 2, to)..][..length(job, 3, 2, to)].to_vec();
        // E2's input at step 3: the round's number, D's message (link B, key 1), then E1's (link C, key 0, place 7).
        let head = 1 + length(job, 2, 0, 2);
        let n = length(job, 2, 1, 2);
        for at in [0, HELD + 10, HELD + packed(COEFFS) + 5] {
            let mut sealer = honest(3).0.remove(2);
            let mut body = inputs[2][head..head + n - TAG].to_vec();
            sealer.pad(0, 7, &inputs[2][head + n - TAG..head + n], &mut body);
            body[at] ^= 1;
            sealer.held[1].copy_from_slice(&body[..HELD]);
            let tag = sealer.link_tag(2, 1, 2, &body);
            sealer.pad(0, 7, &tag, &mut body);
            let mut other = inputs[2][..head].to_vec();
            other.extend_from_slice(&body);
            other.extend_from_slice(&tag);
            let again = honest(3).0.remove(2).round(&other).unwrap().1;
            assert_eq!(
                to(&sent, 1),
                to(&again, 1),
                "the same bytes to E1, byte {at} of E1's message changed"
            );
            assert_ne!(to(&sent, 0), to(&again, 0), "another final of proof 1 to D, byte {at}");
        }
    }

    /// A copy of E2 that D feeds another o^(2), changed at two places of the last coefficient so that d_2 keeps its
    /// value, draws another digest of the dealing. So the first digest of its proof, which D reads, and the
    /// ciphertext of its unchanged d_2 to E1 are new, and D cannot tell that d_2 stayed, which would show a digit of
    /// x_C. A copy fed E2's own input sends E2's reply (the twin).
    #[test]
    fn a_copy_of_the_second_signer_pads_an_unchanged_d2_anew_on_another_dealing() {
        let roles = Roles::new(0, 1, 2).unwrap();
        let job = Job::Generate(roles);
        let (mut states, inputs) = honest(3);
        let second = states.remove(2);
        // D's message to E2 at step 2: link B (key 1), place 6. Take off its pad, change o^(2), and seal it anew.
        let n = length(job, 2, 0, 2);
        let (frame, tag) = (&inputs[2][1..1 + n - TAG], &inputs[2][1 + n - TAG..1 + n]);
        let mut body = frame.to_vec();
        second.pad(1, 6, tag, &mut body);
        let mut dealt2 = unpack(&body[..packed(DEALT)], DEALT).unwrap();
        let c = COEFFS - 1;
        let l = coefficients(second.digits(roles.c())[2 * c + 1]);
        dealt2[4 * c + 2] = add(dealt2[4 * c + 2], l[2]);
        dealt2[4 * c + 3] = sub(dealt2[4 * c + 3], l[1]);
        let mut other = Vec::new();
        pack(&dealt2, &mut other);
        other.extend_from_slice(&body[packed(DEALT)..]);
        let other_tag = second.link_tag(2, 0, 2, &other);
        second.pad(1, 6, &other_tag, &mut other);
        let mut input = vec![3u8];
        input.extend_from_slice(&other);
        input.extend_from_slice(&other_tag);
        input.extend_from_slice(&inputs[2][1 + n..]);
        // Three copies: E2's own run, a twin, and one on the other dealing.
        let copies = [honest(3).0.remove(2), honest(3).0.remove(2)];
        let [twin, copy] = copies;
        let sent = second.round(&inputs[2]).unwrap().1;
        assert_eq!(twin.round(&inputs[2]).unwrap().1, sent, "the twin sends the same");
        let again = copy.round(&input).unwrap().1;
        // Each reply: to D (link B, key 1) the digests of proof 2 and a final; to E1 (link C, key 0) the digest of
        // the dealing, d_2, the levels and a final. Place 11 for both.
        let opener = honest(3).0.remove(2);
        let open = |reply: &[u8], to: usize, key: usize| {
            let (at, n) = (offset(job, 3, 2, to), length(job, 3, 2, to));
            let mut body = reply[at..at + n - TAG].to_vec();
            opener.pad(key, 11, &reply[at + n - TAG..at + n], &mut body);
            body
        };
        let (to_e1, again_to_e1) = (open(&sent, 1, 0), open(&again, 1, 0));
        let d2 = HELD..HELD + packed(COEFFS);
        assert_eq!(to_e1[d2.clone()], again_to_e1[d2.clone()], "d_2 is unchanged");
        assert_ne!(to_e1[..HELD], again_to_e1[..HELD], "another digest of the dealing");
        let at = offset(job, 3, 2, 1);
        assert!(sent[at..][d2.clone()] != again[at..][d2], "the unchanged d_2 goes under another pad");
        assert_ne!(open(&sent, 0, 1)[..DIGEST], open(&again, 0, 1)[..DIGEST], "D reads another first digest");
    }

    /// Each digest of a proof's chain reads sid, the proof's number and its place first. D's digests to E1 at step 2
    /// start with Digest(salt, sid ‖ 0 ‖ 0 ‖ pack(o^(2))), from which the oracle draws the weights, and no other
    /// number, place or sid gives it. The next is Digest(salt, sid ‖ 0 ‖ 1 ‖ M_1) of the first level that D sent E2.
    #[test]
    fn each_digest_of_a_proof_reads_sid_its_number_and_its_place() {
        let job = Job::Generate(Roles::new(0, 1, 2).unwrap());
        let (mut states, inputs) = honest(3);
        let (dealer, first, second) = (states.remove(0), states.remove(0), states.remove(0));
        let mut statement = Vec::new();
        pack(&dealer.work.dealt2, &mut statement);
        let salt = dealer.salt(0, 2, 0);
        // D's message to E1 at step 2: link A (key 2), place 6, first in E1's input after the round's number.
        let n = length(job, 2, 0, 1);
        let mut digests = inputs[1][1..1 + n - TAG].to_vec();
        first.pad(2, 6, &inputs[1][1 + n - TAG..1 + n], &mut digests);
        let sid = dealer.sid;
        assert_eq!(
            digests[..DIGEST],
            start_chain(&sid, 0, &salt, &statement)[..],
            "g_0 is the digest of sid, 0 and the statement"
        );
        assert_ne!(digests[..DIGEST], start_chain(&sid, 1, &salt, &statement)[..], "another number");
        assert_ne!(digests[..DIGEST], start_chain(&[0; 64], 0, &salt, &statement)[..], "another sid");
        assert_ne!(digests[..DIGEST], named_digest(&salt, &sid, 0, 1, &statement)[..], "another place");
        let mut data = sid.to_vec();
        data.extend_from_slice(&[0, 0]);
        data.extend_from_slice(&statement);
        assert_eq!(start_chain(&sid, 0, &salt, &statement), hash::digest(&salt, &data).to_vec());
        // D's message to E2 at step 2: link B (key 1), place 6, first in E2's input; M_1 follows the statement.
        let n = length(job, 2, 0, 2);
        let mut body = inputs[2][1..1 + n - TAG].to_vec();
        second.pad(1, 6, &inputs[2][1 + n - TAG..1 + n], &mut body);
        let level = &body[packed(DEALT)..packed(DEALT) + level_sizes(0)[0]];
        assert_eq!(
            digests[DIGEST..2 * DIGEST],
            named_digest(&salt, &sid, 0, 1, level)[..],
            "g_1: place 1, then M_1"
        );
        assert_ne!(digests[DIGEST..2 * DIGEST], named_digest(&salt, &sid, 0, 2, level)[..], "another place");
        assert!(
            matches!(coin(&dealer.sid, &digests, 0), Coin::Oracle(sid, g) if sid == dealer.sid && g[..] == digests[..DIGEST])
        );
    }

    /// A copy that reaches another session holds other pair keys. With party 2 at another clock its nonce, and so
    /// sid, change; party 1 still encapsulates the same shared secret to party 0, since that link reads nothing of
    /// party 2, yet from step 2 on every party holds another key on every link. At the same clock all is the same.
    #[test]
    fn a_copy_that_reaches_another_session_holds_other_pair_keys() {
        let secret = |clock| at_step(2, clock, None, None).unwrap().0.remove(1).keys[2];
        assert_eq!(secret(5), secret(6), "one shared secret between parties 0 and 1 at either clock");
        let keys =
            |clock| at_step(3, clock, None, None).unwrap().0.iter().map(|s| *s.keys).collect::<Vec<_>>();
        let (a, b, c) = (keys(5), keys(5), keys(6));
        assert_eq!(a, b, "the twin: one clock, one set of pair keys");
        assert_eq!(a[0][2], a[1][2], "parties 0 and 1 agree on their pair key");
        assert_ne!(a[1][2], secret(5), "the pair key is not the shared secret");
        for i in 0..3 {
            for j in 0..3 {
                if j != i {
                    assert_ne!(a[i][j], c[i][j], "party {i}, key {j}, at another clock");
                }
            }
        }
    }

    /// A party's own seed reads the secret of its identity: one fresh seed under two identities gives two own
    /// seeds, nonces and encapsulation keys, and under one identity the same (the twin).
    #[test]
    fn the_own_seed_reads_the_identity() {
        let roles = Roles::new(0, 1, 2).unwrap();
        let keys = [vec![1], vec![2], vec![3]];
        let party = |identity: u8| Listed::new(0, roles, &keys, &[3; 32], &[identity; 32], 0).unwrap().state;
        let (a, b, c) = (party(1), party(1), party(2));
        assert_eq!((*a.own, a.nonce, a.kem_seed(1)), (*b.own, b.nonce, b.kem_seed(1)), "the twin");
        assert_ne!(a.own, c.own);
        assert_ne!(a.nonce, c.nonce);
        assert_ne!(a.kem_seed(1), c.kem_seed(1));
        assert_ne!(*a.own, [3; 32], "the own seed is not the fresh seed");
    }

    /// Each point of a proof reads the coins before it: the point after g_0, g_1 and g_2 is drawn from g_0, the head
    /// of the weights' stream, g_1, the bytes of the point after g_1, and g_2, recomputed here step by step; leaving
    /// that earlier point out of the input gives another point.
    #[test]
    fn each_point_reads_the_coins_before_it() {
        let sid = [3u8; 64];
        let mut chain = [5u8; 3 * DIGEST];
        chain[DIGEST] = 6;
        chain[2 * DIGEST] = 7;
        let mut input = chain[..DIGEST].to_vec();
        let mut head = [0u8; 32];
        hash::coin(&sid, &chain[..DIGEST]).squeeze(&mut head);
        input.extend_from_slice(&head);
        input.extend_from_slice(&chain[DIGEST..2 * DIGEST]);
        let first = F::coin(&mut hash::coin(&sid, &input));
        assert!(point(&sid, &chain[..2 * DIGEST]) == first, "the point after g_1");
        let mut without = input.clone();
        without.extend_from_slice(&chain[2 * DIGEST..]);
        let mut bytes = [0u8; F::BYTES];
        first.to_bytes(&mut bytes);
        input.extend_from_slice(&bytes);
        input.extend_from_slice(&chain[2 * DIGEST..]);
        let second = F::coin(&mut hash::coin(&sid, &input));
        assert!(last_coin(&sid, &chain) == second);
        assert!(last_coin(&sid, &chain) != F::coin(&mut hash::coin(&sid, &without)));
        assert!(matches!(coin(&sid, &chain, 2), Coin::Point(p) if p == second));
    }

    /// The echo's key names its sender: the echo from party 0 to party 1 differs from the one from 1 to 0, which the
    /// two make under one pair key, so an echo that the network returns to its sender fails; the twin is equal.
    #[test]
    fn the_echo_reads_its_sender() {
        let state = honest(9).0.remove(0);
        assert_eq!(state.echo_tag(0, 1), state.echo_tag(0, 1), "the twin");
        assert_ne!(state.echo_tag(0, 1), state.echo_tag(1, 0));
    }

    /// The coins of an encapsulation follow the peer's encapsulation key (one seed gives other coins for another key,
    /// the same coins for the same key), and round 1 encapsulates under them.
    #[test]
    fn the_coins_of_an_encapsulation_follow_the_peers_key() {
        let state = Keygen::new(2, Roles::new(0, 1, 2).unwrap(), &[42; 32], 0).unwrap();
        let (one, two) = (ext::public_key(&[1; 64]), ext::public_key(&[2; 64]));
        assert_eq!(state.coins(0, &one), state.coins(0, &one), "the twin: one key, one set of coins");
        assert_ne!(state.coins(0, &one), state.coins(0, &two));
        let (mut states, inputs) = honest(1);
        let mut third = states.remove(2);
        let parts = third.receive(&inputs[2]).unwrap();
        let mut want = Vec::new();
        for peer in 0..2 {
            let at = NONCE + (2 - peer - 1) * ext::EK_LEN;
            let ek = &parts[peer][at..at + ext::EK_LEN];
            want.extend_from_slice(&ext::encapsulate(ek, &third.coins(peer, ek)).unwrap().0);
        }
        assert_eq!(third.advance(&inputs[2]).unwrap().1, want);
    }

    /// E2 accepts proof 0 (E1's final), then proof 1 (D's final), as the text orders them: with both finals false
    /// it gives the refusal of proof 0 (Malformed, for a final one byte short), with only D's false that of proof 1
    /// (Proof, for another last coin), and with neither it passes.
    #[test]
    fn the_second_signer_accepts_proof_zero_then_proof_one() {
        let roles = Roles::new(0, 1, 2).unwrap();
        let outcome = |zero: bool, one: bool| {
            let (mut states, inputs) = honest(4);
            let mut second = states.remove(2);
            let mut parts = second.receive(&inputs[2]).unwrap();
            if zero {
                parts[1].pop();
            }
            if one {
                parts[0][2 * F::BYTES] ^= 1;
            }
            second.settle(roles, &parts).err()
        };
        assert_eq!(outcome(false, false), None, "the twin passes");
        assert_eq!(outcome(false, true), Some(Abort::Proof));
        assert_eq!(outcome(true, false), Some(Abort::Malformed));
        assert_eq!(outcome(true, true), Some(Abort::Malformed));
    }

    /// Each test over a list sees two equal faults, and a fault that is not the last value.
    #[test]
    fn tests_over_lists_see_two_equal_faults_and_an_early_one() {
        assert!(same(&[1, 1, 3], &[1, 1, 3]) && !same(&[0, 0, 3], &[1, 1, 3]));
        assert!(same_values(&[1, 1, 3], &[1, 1, 3]) && !same_values(&[0, 0, 3], &[1, 1, 3]));
        assert!(below_q(&[Q - 1, 0, 0]) && !below_q(&[Q, Q, 0]));
        assert!(short(&[4, Q - 4, 0]) && !short(&[5, 5, 0]));
        assert!(low_part(&[4096, Q - 4095, 0]) && !low_part(&[4097, 4097, 0]) && !low_part(&[4097, 0, 0]));
        for (first, taken) in [(Q - 1, true), (Q, false)] {
            let (mut values, mut bytes) = (vec![0; 256], Vec::new());
            values[..2].fill(first);
            pack(&values, &mut bytes);
            assert_eq!(unpack(&bytes, 256).is_ok(), taken);
            assert!(unpack(&bytes[1..], 256).is_err() && unpack(&[&bytes[..], &[0]].concat(), 256).is_err());
        }
    }
}
