//! Signing (the specification's section 6): the steps of an attempt after the message, the public test, and
//! the assembly of a signature.
//!
//! E1 calls [start], [open], and [finish] or [skipped]; E2 calls [answer], and [test], [skip] or [close]. Each call
//! takes the key and the batch by reference and the state of the attempt by value, and gives the next state with a
//! message for the other signer. The caller's duties: an attempt takes one message, once; E1 marks the nonce spent
//! before it sends message 3, and E2 before it calls [test] or [skip]; an attempt that [open] closes never goes on;
//! E2 tests no attempt of a message after one that it released, and skips it instead.
//!
//! Each signer takes the formatted message M' of FIPS 204's ML-DSA.Sign (0, the length of the context, the context
//! and the message), which Party forms, and computes mu from it and the key's tr. Pieces are named as in section 1:
//! own is A for E1 and B for E2, and common is C. Every message ends with a MAC of 32 bytes, [hash::mac] under the
//! batch's key from the pair key of C with the label "nunatak/sign-N" for message N, over the transcript: the batch's
//! sid (64 bytes), the attempt (4 bytes, little endian), the length of M' (8 bytes, little endian), M', each earlier
//! message whole, and this message's body. A vector is packed value after value, low bit first, as SimpleBitPack
//! does. Sizes are in bytes:
//!
//! | Message | From | Body | With the MAC |
//! |-|-|-|-|
//! | 1 | E1 | eta_A (768, 4 bits a value), its tag (32) | 832 |
//! | 2 | E2 | eta_B (768), its tag (32), the top 16 bits of each psi'_B (3072) | 3904 |
//! | 3 | E1 | psi'_A (4416, 23 bits a value), psi_A (3680), tau_A (27) | 8155 |
//! | 4, release | E2 | the byte 1, the low 7 bits of each psi'_B (1344), psi_B (3680), tau_B (27), u_B (480, 3 bits a value), m_B + 171 (1440, 9 bits a value) | 7004 |
//! | 4, reject | E2 | the byte 0 | 33 |
//! | close, in place of 3 | E1 | none; the MAC has the label "nunatak/sign-close" | 32 |
//! | skip, in place of 4 | E2 | none; the MAC has the label "nunatak/sign-skip" | 32 |
//!
//! A top value k names the values 128 k to 128 k + 127 of psi'_B, cut at q - 1 for the last k, 65472. A value that
//! should lie below q and arrives as q or more, a top value above 65472, or a mask value above 341 is malformed.
//!
//! E1 tests early, in step 3: the interval of psi' that the top bits leave must lie inside the window of (T1) with no
//! wrap, and (T2) must pass for every value in it, counting each coefficient where r+ at the top of the interval or
//! r- at its bottom could give a hint. Otherwise E1 closes the attempt. After a release E1 refuses with
//! [Abort::Verify] if its own test fails, if a division by 8 in z is not exact, or if the signature does not verify.
use crate::Abort;
use crate::field::Gf256;
use crate::hash::{self, Key, Sid};
use crate::params::{
    COMMIT_LEN, EARLY_BITS, G, GAMMA2, HINT_DOWN, HINT_UP, LATE_BITS, MASK_LOW, MASK_VALUES, NONCE_LEN,
    OMEGA, Q, SIG_LEN, T1_END, T1_LOW, T3_END, T3_LOW,
};
use crate::tags::{self, Chi, FIELD_BYTES, KEY_TAGS, TAG_BYTES, Tag};
use mldsa::hash::commitment_hash;
use mldsa::ring::{add, centre, from_signed, mul, multiply_out, ntt};
use mldsa::sample::challenge;
use mldsa::{MAX_K, MAX_L, Poly, PublicKey, Set};
use zeroize::{Zeroize, Zeroizing};

/// Bits of a value below q.
const WIDE: u32 = 23;
/// Bits of a value of eta or w1.
const NIBBLE: u32 = 4;
/// Bits of a dither u.
const DITHER_BITS: u32 = 3;
/// Bits of a value of m + 171.
const MASK_BITS: u32 = 9;
/// Bytes of a MAC between the signers.
const MAC_BYTES: usize = 32;
/// Bytes of a packed eta.
const ETA_BYTES: usize = COMMIT_LEN * NIBBLE as usize / 8;
/// Bytes of a packed psi.
const NONCE_BYTES: usize = NONCE_LEN * WIDE as usize / 8;
/// Bytes of a packed psi'.
const COMMIT_BYTES: usize = COMMIT_LEN * WIDE as usize / 8;
/// Bytes of the top bits of psi'_B.
const TOP_BYTES: usize = COMMIT_LEN * EARLY_BITS as usize / 8;
/// Bytes of the low bits of psi'_B.
const LOW_BYTES: usize = COMMIT_LEN * LATE_BITS as usize / 8;
/// Bytes of a packed dither u.
const DITHER_BYTES: usize = NONCE_LEN * DITHER_BITS as usize / 8;
/// Bytes of a packed mask m.
const MASK_BYTES: usize = NONCE_LEN * MASK_BITS as usize / 8;
/// The last top value of a psi'_B: 128 times it is q - 1.
const LAST_TOP: u32 = (Q - 1) >> LATE_BITS;

/// Bytes of message 1.
pub const MESSAGE_1: usize = ETA_BYTES + FIELD_BYTES + MAC_BYTES;
/// Bytes of message 2.
pub const MESSAGE_2: usize = ETA_BYTES + FIELD_BYTES + TOP_BYTES + MAC_BYTES;
/// Bytes of message 3.
pub const MESSAGE_3: usize = COMMIT_BYTES + NONCE_BYTES + TAG_BYTES + MAC_BYTES;
/// Bytes of message 4 when E2 releases.
pub const RELEASE: usize = 1 + LOW_BYTES + NONCE_BYTES + TAG_BYTES + DITHER_BYTES + MASK_BYTES + MAC_BYTES;
/// Bytes of message 4 when E2 rejects.
pub const REJECT: usize = 1 + MAC_BYTES;

/// What a signer holds of the key. Pieces are mod q; own is the piece shared with the dealer.
pub struct KeyHeld {
    /// s1 of the own piece: 1280 values.
    pub own1: Vec<u32>,
    /// s2 of the own piece: 1536 values.
    pub own2: Vec<u32>,
    /// s1 of piece C.
    pub common1: Vec<u32>,
    /// s2 of piece C.
    pub common2: Vec<u32>,
    /// t0, the low part of t: 1536 values, public.
    pub t0: Vec<u32>,
    /// The public key.
    pub pk: PublicKey,
}

impl Drop for KeyHeld {
    fn drop(&mut self) {
        self.own1.zeroize();
        self.own2.zeroize();
        self.common1.zeroize();
        self.common2.zeroize();
    }
}

/// What a signer holds for a batch.
pub struct BatchHeld {
    /// The batch's name.
    pub sid: Sid,
    /// The dealer's key tags U_k on the own piece, under the other signer's key: 256 tags.
    pub key_tags: Vec<Tag>,
    /// The key that checks the other signer's tags.
    pub chi: Chi,
    /// The masks K_k of the other signer's key tags: 256 tags.
    pub key_masks: Vec<Tag>,
    /// The key of the MACs between the signers, drawn from seed C.
    pub mac_key: Key,
}

impl Drop for BatchHeld {
    fn drop(&mut self) {
        self.key_tags.zeroize();
        self.key_masks.zeroize();
        self.mac_key.zeroize();
    }
}

/// What a signer holds for one attempt. Each pair is [own piece, piece C]. The steps take it in a box, so that the call
/// leaves no copy of its tags, masks and keys on the stack.
pub struct Held {
    /// The attempt's number in the batch.
    pub attempt: u32,
    /// xi_J = X_J mod q: 1280 values each.
    pub xi: [Vec<u32>; 2],
    /// u_J = X_J mod 8.
    pub dither: [Vec<u8>; 2],
    /// m_J, from -171 to 170.
    pub mask: [Vec<i32>; 2],
    /// g, the rounding of the nonce: 1280 values below 8.
    pub rounding: Vec<u8>,
    /// xi'_J: 1536 values each.
    pub xi2: [Vec<u32>; 2],
    /// The own eta: 1536 values below 16.
    pub eta: Vec<u8>,
    /// w1 + eta_A + eta_B mod 16.
    pub masked: Vec<u8>,
    /// The dealer's tag on the own eta.
    pub eta_tag: Gf256,
    /// The dealer's tag chi(xi, 0) + K on the own xi.
    pub nonce_tag: Tag,
    /// The dealer's tag chi(0, xi') + K' on the own xi'.
    pub commit_tag: Tag,
    /// The key (Delta, beta) that checks the other signer's eta.
    pub eta_key: (Gf256, Gf256),
    /// K, the mask of the other signer's nonce tag.
    pub nonce_mask: Tag,
    /// K', the mask of the other signer's commitment tag.
    pub commit_mask: Tag,
}

impl Drop for Held {
    fn drop(&mut self) {
        self.xi.zeroize();
        self.dither.zeroize();
        self.mask.zeroize();
        self.rounding.zeroize();
        self.xi2.zeroize();
        self.eta.zeroize();
        self.masked.zeroize();
        self.eta_key.0.zeroize();
        self.eta_key.1.zeroize();
        self.nonce_mask.zeroize();
        self.commit_mask.zeroize();
        self.eta_tag.zeroize();
        self.nonce_tag.zeroize();
        self.commit_tag.zeroize();
    }
}

/// What both signers keep through an attempt. Held lies in a box, so that a move of the state leaves no copy of it.
struct Attempt {
    sid: Sid,
    tr: [u8; 64],
    log: Transcript,
    held: Box<Held>,
}

impl Attempt {
    /// Whether the key and the batch are those of the attempt's start.
    fn matches(&self, key: &KeyHeld, batch: &BatchHeld) -> bool {
        self.sid == batch.sid && self.tr == key.pk.tr
    }
}

/// E1 after step 1.
pub struct Started {
    at: Attempt,
    mu: [u8; 64],
}

/// E1 after step 3.
pub struct Opened {
    at: Attempt,
    mu: [u8; 64],
    c_tilde: [u8; 64],
    c: Poly,
    w1: Vec<u32>,
    high: Vec<u32>,
    own: Responses,
}

/// What E1's step 3 gives.
// The state moves once an attempt, so its size costs nothing.
#[allow(clippy::large_enum_variant)]
pub enum Step3 {
    /// (T1) or (T2) can fail for some value of the low bits of psi'_B. The attempt ends, its nonce stays free, and
    /// the close goes to E2.
    Closed(Vec<u8>),
    /// The attempt goes on with message 3, which the caller sends once it has marked the nonce spent.
    Opened(Opened, Vec<u8>),
}

/// E2 after step 2.
pub struct Answered {
    at: Attempt,
    c: Poly,
    w1: Vec<u32>,
    own: Responses,
}

/// The responses of a signer's two pieces, [own, C]: psi_J = xi_J + 8 c s1_J and psi'_J = xi'_J - 16 c s2_J mod q.
struct Responses {
    nonce: [Vec<u32>; 2],
    commit: [Vec<u32>; 2],
}

impl Drop for Responses {
    fn drop(&mut self) {
        self.nonce.zeroize();
        self.commit.zeroize();
    }
}

/// The other signer's opened values: psi, psi' and their tag, and after a release its dither u and mask m.
struct Other {
    nonce: Vec<u32>,
    commit: Vec<u32>,
    tag: Tag,
    dither: Vec<u32>,
    mask: Vec<i32>,
}

/// The bytes that the MACs of an attempt cover.
struct Transcript {
    bytes: Vec<u8>,
}

impl Drop for Transcript {
    fn drop(&mut self) {
        self.bytes.zeroize();
    }
}

impl Transcript {
    fn new(sid: &Sid, attempt: u32, formatted: &[u8]) -> Transcript {
        Transcript { bytes: transcript(sid, attempt, formatted) }
    }

    /// Appends a body and its MAC, and gives the message.
    fn send(&mut self, key: &Key, step: u8, body: Vec<u8>) -> Vec<u8> {
        let mut message = body;
        self.bytes.extend_from_slice(&message);
        let tag = mac(key, step, &self.bytes);
        self.bytes.extend_from_slice(&tag);
        message.extend_from_slice(&tag);
        message
    }

    /// Appends a message that ends with its MAC, and tests the MAC. The caller has tested the length.
    fn take(&mut self, key: &Key, step: u8, message: &[u8]) -> bool {
        let body = message.len() - MAC_BYTES;
        self.bytes.extend_from_slice(&message[..body]);
        let tag = mac(key, step, &self.bytes);
        self.bytes.extend_from_slice(&message[body..]);
        same_mac(&tag, &message[body..])
    }
}

/// Whether a received MAC of 32 bytes is the expected one. The verdict is public.
fn same_mac(expected: &[u8; MAC_BYTES], got: &[u8]) -> bool {
    let mut d = 0;
    for i in 0..MAC_BYTES {
        d |= expected[i] ^ got[i];
    }
    ct::open(d == 0)
}

/// The start of an attempt's transcript: sid, the attempt (4 bytes, little endian), the length of M' (8 bytes,
/// little endian) and M'.
pub fn transcript(sid: &Sid, attempt: u32, formatted: &[u8]) -> Vec<u8> {
    let mut t = Vec::with_capacity(76 + formatted.len() + MESSAGE_1 + MESSAGE_2 + MESSAGE_3 + RELEASE);
    t.extend_from_slice(sid);
    t.extend_from_slice(&attempt.to_le_bytes());
    t.extend_from_slice(&(formatted.len() as u64).to_le_bytes());
    t.extend_from_slice(formatted);
    t
}

/// The MAC of message step, over a transcript that ends with the message's body.
pub fn mac(key: &Key, step: u8, transcript: &[u8]) -> [u8; MAC_BYTES] {
    let mut label = *b"nunatak/sign-0";
    label[13] = b'0' + step;
    hash::mac(key, &label, transcript)
}

/// E1, step 1: starts the attempt on the formatted message M' and gives message 1, eta_A and its tag.
pub fn start(
    key: &KeyHeld,
    batch: &BatchHeld,
    held: Box<Held>,
    formatted: &[u8],
) -> Result<(Started, Vec<u8>), Abort> {
    ct::wiped!(64 << 10, {
        if !fits(key, batch, &held) {
            return Err(Abort::Malformed);
        }
        let mu = hash_mu(key, formatted);
        let mut log = Transcript::new(&batch.sid, held.attempt, formatted);
        let mut body = Vec::with_capacity(MESSAGE_1);
        pack(&Zeroizing::new(widen(&held.eta)), NIBBLE, &mut body);
        body.extend_from_slice(&tags::field_bytes(&held.eta_tag));
        let message = log.send(&batch.mac_key, 1, body);
        Ok((Started { at: Attempt { sid: batch.sid, tr: key.pk.tr, log, held }, mu }, message))
    })
}

/// E2, before step 2: the length and the MAC of message 1 alone, which need nothing of the key or the attempt, so
/// that a start from anyone costs little.
pub fn check_start(
    mac_key: &Key,
    sid: &Sid,
    attempt: u32,
    formatted: &[u8],
    message: &[u8],
) -> Result<(), Abort> {
    ct::wiped!(16 << 10, {
        if message.len() != MESSAGE_1 {
            return Err(Abort::Malformed);
        }
        let mut log = Transcript::new(sid, attempt, formatted);
        if !log.take(mac_key, 1, message) {
            return Err(Abort::Mac);
        }
        Ok(())
    })
}

/// E2, step 2: checks message 1 on its own formatted message M', computes w1 and the challenge, and gives message 2,
/// eta_B with its tag and the top bits of psi'_B.
pub fn answer(
    key: &KeyHeld,
    batch: &BatchHeld,
    held: Box<Held>,
    formatted: &[u8],
    message: &[u8],
) -> Result<(Answered, Vec<u8>), Abort> {
    ct::wiped!(96 << 10, {
        if !fits(key, batch, &held) || message.len() != MESSAGE_1 {
            return Err(Abort::Malformed);
        }
        let mut log = Transcript::new(&batch.sid, held.attempt, formatted);
        if !log.take(&batch.mac_key, 1, message) {
            return Err(Abort::Mac);
        }
        let other = unpack(message, 0, COMMIT_LEN, NIBBLE);
        if !eta_passes(&held.eta_key.0, &held.eta_key.1, &other, message) {
            return Err(Abort::Tag);
        }
        let w1 = unmask(&held.masked, &held.eta, &other);
        let (_, c) = challenge_of(&hash_mu(key, formatted), &w1);
        let own = responses(key, &held, &transform(&c));
        let mut body = Vec::with_capacity(MESSAGE_2);
        pack(&Zeroizing::new(widen(&held.eta)), NIBBLE, &mut body);
        body.extend_from_slice(&tags::field_bytes(&held.eta_tag));
        pack(&Zeroizing::new(tops(&own.commit[0])), EARLY_BITS, &mut body);
        let reply = log.send(&batch.mac_key, 2, body);
        Ok((Answered { at: Attempt { sid: batch.sid, tr: key.pk.tr, log, held }, c, w1, own }, reply))
    })
}

/// E1, step 3: checks message 2, computes the challenge and tests early. It closes the attempt, or gives message 3,
/// psi'_A, psi_A and tau_A.
pub fn open(key: &KeyHeld, batch: &BatchHeld, state: Started, message: &[u8]) -> Result<Step3, Abort> {
    ct::wiped!(96 << 10, {
        let Started { mut at, mu } = state;
        if !at.matches(key, batch) {
            return Err(Abort::Order);
        }
        if message.len() != MESSAGE_2 {
            return Err(Abort::Malformed);
        }
        if !at.log.take(&batch.mac_key, 2, message) {
            return Err(Abort::Mac);
        }
        let high = unpack(message, ETA_BYTES + FIELD_BYTES, COMMIT_LEN, EARLY_BITS);
        if !all_below(&high, LAST_TOP + 1) {
            return Err(Abort::Malformed);
        }
        let other = unpack(message, 0, COMMIT_LEN, NIBBLE);
        if !eta_passes(&at.held.eta_key.0, &at.held.eta_key.1, &other, message) {
            return Err(Abort::Tag);
        }
        let w1 = unmask(&at.held.masked, &at.held.eta, &other);
        let (c_tilde, c) = challenge_of(&mu, &w1);
        let c_hat = transform(&c);
        let own = responses(key, &at.held, &c_hat);
        if !early(&own, &high, &w1, &times_t0(key, &c_hat)) {
            return Ok(Step3::Closed(
                hash::mac(&batch.mac_key, b"nunatak/sign-close", &at.log.bytes).to_vec(),
            ));
        }
        let tau = tags::plus(
            &tags::plus(&at.held.nonce_tag, &at.held.commit_tag),
            &tags::combine(&c, &batch.key_tags),
        );
        let mut body = Vec::with_capacity(MESSAGE_3);
        pack(&own.commit[0], WIDE, &mut body);
        pack(&own.nonce[0], WIDE, &mut body);
        tags::encode(&tau, &mut body);
        let reply = at.log.send(&batch.mac_key, 3, body);
        Ok(Step3::Opened(Opened { at, mu, c_tilde, c, w1, high, own }, reply))
    })
}

/// E2, step 4: checks message 3 and tau_A, and runs the test. It gives the verdict and message 4: the release
/// (the low bits of psi'_B, psi_B, tau_B, u_B and m_B) if the test passes, and else the reject.
pub fn test(
    key: &KeyHeld,
    batch: &BatchHeld,
    state: Answered,
    message: &[u8],
) -> Result<(bool, Vec<u8>), Abort> {
    ct::wiped!(96 << 10, {
        let Answered { mut at, c, w1, own } = state;
        if !at.matches(key, batch) {
            return Err(Abort::Order);
        }
        if message.len() != MESSAGE_3 {
            return Err(Abort::Malformed);
        }
        if !at.log.take(&batch.mac_key, 3, message) {
            return Err(Abort::Mac);
        }
        let other = opening(message)?;
        if !tags::same(&other.tag, &expected(batch, &at.held, &c, &other)) {
            return Err(Abort::Tag);
        }
        // The sums of a rejected attempt never leave, so they are wiped.
        let psi = Zeroizing::new(sum(&other.nonce, &own.nonce));
        let psi2 = Zeroizing::new(sum(&other.commit, &own.commit));
        let pass = passes(&psi, &psi2, &w1, &times_t0(key, &transform(&c)));
        let body = if pass { release(batch, &at.held, &own, &c) } else { vec![0] };
        Ok((pass, at.log.send(&batch.mac_key, 4, body)))
    })
}

/// E1, step 5: checks message 4. On a reject it gives None. On a release it checks tau_B, runs the test, computes
/// z and the hint, and gives the signature if it verifies.
pub fn finish(
    key: &KeyHeld,
    batch: &BatchHeld,
    state: Opened,
    message: &[u8],
) -> Result<Option<Vec<u8>>, Abort> {
    ct::wiped!(128 << 10, {
        let Opened { mut at, mu, c_tilde, c, w1, high, own } = state;
        if !at.matches(key, batch) {
            return Err(Abort::Order);
        }
        let released = message.len() == RELEASE && message[0] == 1;
        let rejected = message.len() == REJECT && message[0] == 0;
        if !released && !rejected {
            return Err(Abort::Malformed);
        }
        if !at.log.take(&batch.mac_key, 4, message) {
            return Err(Abort::Mac);
        }
        if rejected {
            return Ok(None);
        }
        let other = released_values(message, &high)?;
        if !tags::same(&other.tag, &expected(batch, &at.held, &c, &other)) {
            return Err(Abort::Tag);
        }
        let psi = Zeroizing::new(sum(&other.nonce, &own.nonce));
        let psi2 = Zeroizing::new(sum(&other.commit, &own.commit));
        if !passes(&psi, &psi2, &w1, &times_t0(key, &transform(&c))) {
            return Err(Abort::Verify);
        }
        match response(&psi, &at.held, &other) {
            Some(z) => signature(key, &mu, &c_tilde, &z, &w1),
            None => Err(Abort::Verify),
        }
    })
}

/// E2: checks E1's close of an attempt after message 2. The attempt ends, and the caller frees its nonce unless it
/// is spent.
pub fn close(key: &KeyHeld, batch: &BatchHeld, state: Answered, message: &[u8]) -> Result<(), Abort> {
    ct::wiped!(16 << 10, {
        let Answered { at, .. } = state;
        if !at.matches(key, batch) {
            return Err(Abort::Order);
        }
        if message.len() != MAC_BYTES {
            return Err(Abort::Malformed);
        }
        if !same_mac(&hash::mac(&batch.mac_key, b"nunatak/sign-close", &at.log.bytes), message) {
            return Err(Abort::Mac);
        }
        Ok(())
    })
}

/// E2: takes message 3 of an attempt that it does not test, since the session has released an attempt, and gives
/// the skip: a MAC over the transcript through message 3.
pub fn skip(key: &KeyHeld, batch: &BatchHeld, state: Answered, message: &[u8]) -> Result<Vec<u8>, Abort> {
    ct::wiped!(16 << 10, {
        let Answered { mut at, .. } = state;
        if !at.matches(key, batch) {
            return Err(Abort::Order);
        }
        if message.len() != MESSAGE_3 {
            return Err(Abort::Malformed);
        }
        if !at.log.take(&batch.mac_key, 3, message) {
            return Err(Abort::Mac);
        }
        Ok(hash::mac(&batch.mac_key, b"nunatak/sign-skip", &at.log.bytes).to_vec())
    })
}

/// E1: checks E2's skip of an attempt that it opened. The attempt ends with no signature.
pub fn skipped(key: &KeyHeld, batch: &BatchHeld, state: Opened, message: &[u8]) -> Result<(), Abort> {
    ct::wiped!(16 << 10, {
        let Opened { at, .. } = state;
        if !at.matches(key, batch) {
            return Err(Abort::Order);
        }
        if message.len() != MAC_BYTES {
            return Err(Abort::Malformed);
        }
        if !same_mac(&hash::mac(&batch.mac_key, b"nunatak/sign-skip", &at.log.bytes), message) {
            return Err(Abort::Mac);
        }
        Ok(())
    })
}

/// Whether the tag after the packed eta of message 1 or 2 is the dealer's tag on eta, the message's 1536 values.
fn eta_passes(delta: &Gf256, beta: &Gf256, eta: &[u32], message: &[u8]) -> bool {
    tags::eta_matches(delta, beta, &Zeroizing::new(narrow(eta)), &tags::field_from(message, ETA_BYTES))
}

/// Numbers below 256 as bytes.
fn narrow(v: &[u32]) -> Vec<u8> {
    let mut out = vec![0u8; v.len()];
    for i in 0..v.len() {
        out[i] = v[i] as u8;
    }
    out
}

/// Whether the key, the batch and the attempt have the shapes of ML-DSA-65.
fn fits(key: &KeyHeld, batch: &BatchHeld, held: &Held) -> bool {
    let mut ok = key.pk.set == Set::MlDsa65
        && key.own1.len() == NONCE_LEN
        && key.common1.len() == NONCE_LEN
        && key.own2.len() == COMMIT_LEN
        && key.common2.len() == COMMIT_LEN
        && key.t0.len() == COMMIT_LEN
        && batch.key_tags.len() == KEY_TAGS
        && batch.key_masks.len() == KEY_TAGS
        && held.rounding.len() == NONCE_LEN
        && held.eta.len() == COMMIT_LEN
        && held.masked.len() == COMMIT_LEN;
    for i in 0..2 {
        ok = ok
            && held.xi[i].len() == NONCE_LEN
            && held.dither[i].len() == NONCE_LEN
            && held.mask[i].len() == NONCE_LEN
            && held.xi2[i].len() == COMMIT_LEN;
    }
    ok
}

/// The values of message 3: psi'_A, psi_A and tau_A.
fn opening(message: &[u8]) -> Result<Other, Abort> {
    // The other signer's opened values are public once they arrive.
    ct::open_slice(message);
    let commit = unpack(message, 0, COMMIT_LEN, WIDE);
    let nonce = unpack(message, COMMIT_BYTES, NONCE_LEN, WIDE);
    let tag = tags::decode(message, COMMIT_BYTES + NONCE_BYTES);
    match tag {
        Some(tag) if all_below(&commit, Q) && all_below(&nonce, Q) => {
            Ok(Other { nonce, commit, tag, dither: Vec::new(), mask: Vec::new() })
        }
        _ => Err(Abort::Malformed),
    }
}

/// The values of a release: psi'_B from the top bits of message 2 and the low bits here, psi_B, tau_B, u_B and m_B.
fn released_values(message: &[u8], high: &[u32]) -> Result<Other, Abort> {
    let low = unpack(message, 1, COMMIT_LEN, LATE_BITS);
    let mut commit = vec![0; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        commit[i] = high[i] << LATE_BITS | low[i];
    }
    let mut at = 1 + LOW_BYTES;
    let nonce = unpack(message, at, NONCE_LEN, WIDE);
    at += NONCE_BYTES;
    let tag = tags::decode(message, at);
    at += TAG_BYTES;
    let dither = unpack(message, at, NONCE_LEN, DITHER_BITS);
    let raw = unpack(message, at + DITHER_BYTES, NONCE_LEN, MASK_BITS);
    let mut mask = vec![0; NONCE_LEN];
    for i in 0..NONCE_LEN {
        mask[i] = (raw[i] as i32).wrapping_add(MASK_LOW);
    }
    match tag {
        Some(tag) if all_below(&commit, Q) && all_below(&nonce, Q) && all_below(&raw, MASK_VALUES) => {
            Ok(Other { nonce, commit, tag, dither, mask })
        }
        _ => Err(Abort::Malformed),
    }
}

/// The body of a release.
fn release(batch: &BatchHeld, held: &Held, own: &Responses, c: &Poly) -> Vec<u8> {
    let tau = tags::plus(&tags::plus(&held.nonce_tag, &held.commit_tag), &tags::combine(c, &batch.key_tags));
    let mut body = Vec::with_capacity(RELEASE);
    body.push(1);
    pack(&Zeroizing::new(lows(&own.commit[0])), LATE_BITS, &mut body);
    pack(&own.nonce[0], WIDE, &mut body);
    tags::encode(&tau, &mut body);
    pack(&Zeroizing::new(widen(&held.dither[0])), DITHER_BITS, &mut body);
    let mut raw = vec![0; NONCE_LEN];
    for i in 0..NONCE_LEN {
        raw[i] = held.mask[0][i].wrapping_sub(MASK_LOW) as u32;
    }
    pack(&raw, MASK_BITS, &mut body);
    raw.zeroize();
    body
}

/// The tag that the other signer's response must carry: chi(psi, psi') + K + K' + sum c_k K_k.
fn expected(batch: &BatchHeld, held: &Held, c: &Poly, other: &Other) -> Tag {
    let masks =
        tags::plus(&tags::plus(&held.nonce_mask, &held.commit_mask), &tags::combine(c, &batch.key_masks));
    tags::plus(&batch.chi.apply(&other.nonce, &other.commit), &masks)
}

/// z = (psi + g - sum u_J) / 8 - G - sum m_J over the integers, or None unless each division is exact. z is then
/// opened, as step 5 opens it.
fn response(psi: &[u32], held: &Held, other: &Other) -> Option<[Poly; MAX_L]> {
    let mut z = [[0; 256]; MAX_L];
    let mut rest = 0;
    for p in 0..NONCE_LEN / 256 {
        for j in 0..256 {
            let i = 256 * p + j;
            let dither = (held.dither[0][i] as i32)
                .wrapping_add(held.dither[1][i] as i32)
                .wrapping_add(other.dither[i] as i32);
            let t = (psi[i] as i32).wrapping_add(held.rounding[i] as i32).wrapping_sub(dither);
            rest |= t & 7;
            let masks = held.mask[0][i].wrapping_add(held.mask[1][i]).wrapping_add(other.mask[i]);
            z[p][j] = from_signed((t >> 3).wrapping_sub(G as i32).wrapping_sub(masks));
        }
    }
    if ct::open(rest != 0) {
        return None;
    }
    ct::open_slice(&z);
    Some(z)
}

/// The signature (c_tilde, z, h) with the hint that leads to w1, if it verifies.
fn signature(
    key: &KeyHeld,
    mu: &[u8; 64],
    c_tilde: &[u8; 64],
    z: &[Poly; MAX_L],
    w1: &[u32],
) -> Result<Option<Vec<u8>>, Abort> {
    let mut sig = vec![0; SIG_LEN];
    if key.pk.assemble(c_tilde, z, &rows(w1), &mut sig) && key.pk.verify_mu(mu, &sig) {
        Ok(Some(sig))
    } else {
        Err(Abort::Verify)
    }
}

/// The test: (T1) and (T2) on psi', and (T3) on psi. The verdict is public.
fn passes(psi: &[u32], psi2: &[u32], w1: &[u32], ct0: &[i32]) -> bool {
    ct::open((commit_window(psi2, psi2, w1, ct0) | nonce_window(psi)) == 0)
}

/// E1's early test on the interval of psi' that the top bits of psi'_B leave. The verdict is public.
fn early(own: &Responses, high: &[u32], w1: &[u32], ct0: &[i32]) -> bool {
    let mut bottom = vec![0; COMMIT_LEN];
    let mut top = vec![0; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        bottom[i] = add(add(own.commit[0][i], own.commit[1][i]), high[i] << LATE_BITS);
        top[i] = bottom[i].wrapping_add(span(high[i]));
    }
    let verdict = ct::open(commit_window(&bottom, &top, w1, ct0) == 0);
    bottom.zeroize();
    top.zeroize();
    verdict
}

/// The values of psi'_B that a top value leaves beside the least: 127, or 0 for the last top value.
fn span(high: u32) -> u32 {
    if high == LAST_TOP { 0 } else { (1 << LATE_BITS) - 1 }
}

/// Nonzero unless every psi' from bottom to top lies in the window of (T1) and at most omega coefficients could take a
/// hint (T2): those where r+ at the top, or r- at the bottom, passes gamma2 once c t0 is added. V = psi' + w1 - 8 G,
/// r+ = floor((V + 432) / 16) and r- = ceil((V - 429) / 16).
fn commit_window(bottom: &[u32], top: &[u32], w1: &[u32], ct0: &[i32]) -> u32 {
    let mut outside = 0;
    let mut hints: u32 = 0;
    for i in 0..COMMIT_LEN {
        outside |= below(bottom[i], T1_LOW) | (1 ^ below(top[i], T1_END));
        let shift = (w1[i] as i32).wrapping_sub(8 * G as i32);
        let up = ((top[i] as i32).wrapping_add(shift).wrapping_add(HINT_UP) >> 4).wrapping_add(ct0[i]);
        let down = ct0[i].wrapping_sub(HINT_DOWN.wrapping_sub(shift).wrapping_sub(bottom[i] as i32) >> 4);
        hints = hints.wrapping_add(above(up, GAMMA2 as i32) | (1 ^ above(down, -(GAMMA2 as i32))));
    }
    outside | (1 ^ below(hints, OMEGA + 1))
}

/// Nonzero unless every psi lies in the window of (T3).
fn nonce_window(psi: &[u32]) -> u32 {
    let mut outside = 0;
    for i in 0..NONCE_LEN {
        outside |= below(psi[i], T3_LOW) | (1 ^ below(psi[i], T3_END));
    }
    outside
}

/// 1 if a < b, and else 0, for numbers below 2^31.
fn below(a: u32, b: u32) -> u32 {
    a.wrapping_sub(b) >> 31
}

/// 1 if a > b, and else 0, for numbers of size below 2^30.
fn above(a: i32, b: i32) -> u32 {
    (b.wrapping_sub(a) as u32) >> 31
}

/// Whether every value is below bound. For public values.
fn all_below(v: &[u32], bound: u32) -> bool {
    let mut ok = true;
    for i in 0..v.len() {
        if v[i] >= bound {
            ok = false;
        }
    }
    ok
}

/// w1 = masked - the own eta - the other eta, mod 16.
fn unmask(masked: &[u8], eta: &[u8], other: &[u32]) -> Vec<u32> {
    let mut w1 = vec![0; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        w1[i] = (masked[i] as u32).wrapping_sub(eta[i] as u32).wrapping_sub(other[i]) & 15;
    }
    // w1 is public once a signer unmasks it: the specification opens it there.
    ct::open_slice(&w1);
    w1
}

/// mu = H(tr, M'), for the formatted message M'.
fn hash_mu(key: &KeyHeld, formatted: &[u8]) -> [u8; 64] {
    mldsa::hash::mu_internal(&key.pk.tr, formatted)
}

/// The commitment hash of mu and w1, and its challenge c.
fn challenge_of(mu: &[u8; 64], w1: &[u32]) -> ([u8; 64], Poly) {
    let c_tilde = commitment_hash(Set::MlDsa65, mu, &rows(w1));
    (c_tilde, challenge(Set::MlDsa65, &c_tilde))
}

/// The polynomials of a vector of w1's length.
fn rows(v: &[u32]) -> [Poly; MAX_K] {
    let mut out = [[0; 256]; MAX_K];
    for r in 0..COMMIT_LEN / 256 {
        for j in 0..256 {
            out[r][j] = v[256 * r + j];
        }
    }
    out
}

/// The transform of c.
fn transform(c: &Poly) -> Poly {
    let mut c_hat = *c;
    ntt(&mut c_hat);
    c_hat
}

/// The responses of the two pieces under the challenge with transform c_hat.
fn responses(key: &KeyHeld, held: &Held, c_hat: &Poly) -> Responses {
    Responses {
        nonce: [shifted(c_hat, &held.xi[0], &key.own1, 8), shifted(c_hat, &held.xi[1], &key.common1, 8)],
        commit: [
            shifted(c_hat, &held.xi2[0], &key.own2, Q - 16),
            shifted(c_hat, &held.xi2[1], &key.common2, Q - 16),
        ],
    }
}

/// xi + f c s mod q, polynomial by polynomial.
fn shifted(c_hat: &Poly, xi: &[u32], s: &[u32], f: u32) -> Vec<u32> {
    let mut out = vec![0; xi.len()];
    for p in 0..xi.len() / 256 {
        let mut part = [0; 256];
        for j in 0..256 {
            part[j] = s[256 * p + j];
        }
        ntt(&mut part);
        let mut cs = multiply_out(c_hat, &part);
        for j in 0..256 {
            out[256 * p + j] = add(xi[256 * p + j], mul(f, cs[j]));
        }
        part.zeroize();
        cs.zeroize();
    }
    out
}

/// c t0 over the integers. Each value is at most 49 times 2^12 in size, far inside (-q/2, q/2), so the centred
/// product is exact.
fn times_t0(key: &KeyHeld, c_hat: &Poly) -> Vec<i32> {
    let mut out = vec![0; COMMIT_LEN];
    for r in 0..COMMIT_LEN / 256 {
        let mut t = [0; 256];
        for j in 0..256 {
            t[j] = key.t0[256 * r + j];
        }
        ntt(&mut t);
        let ct = multiply_out(c_hat, &t);
        for j in 0..256 {
            out[256 * r + j] = centre(ct[j]);
        }
    }
    out
}

/// The sum of the other signer's piece and the two own pieces, mod q.
fn sum(other: &[u32], own: &[Vec<u32>; 2]) -> Vec<u32> {
    let mut s = vec![0; other.len()];
    for i in 0..other.len() {
        s[i] = add(add(other[i], own[0][i]), own[1][i]);
    }
    s
}

/// The top 16 bits of each value below q.
fn tops(v: &[u32]) -> Vec<u32> {
    let mut out = vec![0; v.len()];
    for i in 0..v.len() {
        out[i] = v[i] >> LATE_BITS;
    }
    out
}

/// The low 7 bits of each value.
fn lows(v: &[u32]) -> Vec<u32> {
    let mut out = vec![0; v.len()];
    for i in 0..v.len() {
        out[i] = v[i] & ((1 << LATE_BITS) - 1);
    }
    out
}

/// Bytes as numbers.
fn widen(v: &[u8]) -> Vec<u32> {
    let mut out = vec![0; v.len()];
    for i in 0..v.len() {
        out[i] = v[i] as u32;
    }
    out
}

/// Appends the values, bits bits each, low bit first, and pads the last byte with zeros. Each value is below 2^bits.
fn pack(values: &[u32], bits: u32, out: &mut Vec<u8>) {
    let mut held: u64 = 0;
    let mut have = 0;
    for i in 0..values.len() {
        held |= (values[i] as u64) << have;
        have += bits;
        while have >= 8 {
            out.push(held as u8);
            held >>= 8;
            have -= 8;
        }
    }
    if have > 0 {
        out.push(held as u8);
    }
}

/// Reads count values of bits bits each from place from. The caller has tested the length.
fn unpack(bytes: &[u8], from: usize, count: usize, bits: u32) -> Vec<u32> {
    let mut out = Vec::with_capacity(count);
    let mask = (1u64 << bits) - 1;
    let mut at = from;
    let mut held: u64 = 0;
    let mut have = 0;
    for _ in 0..count {
        while have < bits {
            held |= (bytes[at] as u64) << have;
            at += 1;
            have += 8;
        }
        out.push((held & mask) as u32);
        held >>= bits;
        have -= bits;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packing_round_trips_and_message_sizes_match_the_header() {
        for bits in [3, 4, 7, 9, 16, 23] {
            let mut v = vec![0; 1536];
            for i in 0..v.len() {
                v[i] = (i as u32).wrapping_mul(2654435761) & ((1 << bits) - 1);
            }
            let mut bytes = vec![9];
            pack(&v, bits, &mut bytes);
            assert_eq!(bytes.len(), 1 + 1536 * bits as usize / 8);
            assert_eq!(unpack(&bytes, 1, 1536, bits), v);
        }
        assert_eq!((MESSAGE_1, MESSAGE_2, MESSAGE_3, RELEASE, REJECT), (832, 3904, 8155, 7004, 33));
        assert_eq!(LAST_TOP, 65472);
    }

    #[test]
    fn the_windows_of_t1_and_t3_end_where_section_6_says() {
        // (T1): [512 + 16 * 196, q - 512 - 16 * 196) = [3648, 8376769); (T3): [128 + 8 * 196, q - 1696).
        let (w1, ct0) = (vec![8; COMMIT_LEN], vec![0; COMMIT_LEN]);
        for (value, inside) in [(3647, false), (3648, true), (8376768, true), (8376769, false)] {
            let mut psi2 = vec![Q / 2; COMMIT_LEN];
            psi2[5] = value;
            assert_eq!(commit_window(&psi2, &psi2, &w1, &ct0) == 0, inside, "psi' = {value}");
        }
        for (value, inside) in [(1695, false), (1696, true), (8378720, true), (8378721, false)] {
            let mut psi = vec![Q / 2; NONCE_LEN];
            psi[9] = value;
            assert_eq!(nonce_window(&psi) == 0, inside, "psi = {value}");
        }
    }

    /// Whether the window passes when count coefficients have these ends, w1 and c t0, and the others sit at V = 0.
    fn passes_with(bottom: u32, top: u32, w1: u32, ct0: i32, count: usize) -> bool {
        let g8 = 8 * 523776;
        let (mut b, mut t) = (vec![g8; COMMIT_LEN], vec![g8; COMMIT_LEN]);
        let (mut w, mut c) = (vec![0; COMMIT_LEN], vec![0; COMMIT_LEN]);
        for i in 0..count {
            (b[i], t[i], w[i], c[i]) = (bottom, top, w1, ct0);
        }
        commit_window(&b, &t, &w, &c) == 0
    }

    #[test]
    fn the_hint_count_takes_each_way_a_hint_can_be_forced_at_its_edge() {
        // At V = 0, r+ = 27 and r- = -26; gamma2 = 261888, and 55 hints pass while 56 fail.
        let g8 = 8 * 523776;
        assert!(passes_with(g8, g8, 0, 261861, 56), "r+ + c t0 = gamma2 is no hint");
        assert!(
            passes_with(g8, g8, 0, 261862, 55) && !passes_with(g8, g8, 0, 261862, 56),
            "r+ + c t0 > gamma2"
        );
        assert!(passes_with(g8, g8, 0, -261861, 56), "r- + c t0 > -gamma2 is no hint");
        assert!(
            passes_with(g8, g8, 0, -261862, 55) && !passes_with(g8, g8, 0, -261862, 56),
            "r- + c t0 <= -gamma2"
        );
        // V holds w1: psi' = 8 G - 15 with w1 = 15 is V = 0, and with w1 = 0 it is V = -15, where r+ = 26.
        assert!(
            !passes_with(g8 - 15, g8 - 15, 15, 261862, 56) && passes_with(g8 - 15, g8 - 15, 0, 261862, 56)
        );
        // r+ is taken at the top of an interval (V = 127 gives 34), and r- at its bottom (V = -127 gives -34).
        assert!(!passes_with(g8, g8 + 127, 0, 261855, 56) && passes_with(g8, g8, 0, 261855, 56));
        assert!(!passes_with(g8 - 127, g8, 0, -261854, 56) && passes_with(g8, g8, 0, -261854, 56));
    }

    #[test]
    fn r_plus_and_r_minus_bound_r_for_every_dither_and_mask() {
        // r = (V - U') / 16 - m' for U' in [0, 45] and m' in [-27, 24], whenever V - U' is a multiple of 16.
        for v in -2000i32..2000 {
            let up = (v + HINT_UP) >> 4;
            let down = -((HINT_DOWN - v) >> 4);
            for u in 0..=45 {
                if (v - u).rem_euclid(16) != 0 {
                    continue;
                }
                for m in -27..=24 {
                    let r = (v - u) / 16 - m;
                    assert!(down <= r && r <= up, "V {v}, U' {u}, m' {m}");
                }
            }
            assert!(up * 16 <= v + HINT_UP && down * 16 >= v - HINT_DOWN);
        }
    }

    #[test]
    fn two_equal_remainders_mod_8_give_no_response_beside_a_twin() {
        let (zero, none) = (Gf256([0; 4]), || [Vec::new(), Vec::new()]);
        let held = Held {
            attempt: 0,
            xi: none(),
            dither: [vec![0; NONCE_LEN], vec![0; NONCE_LEN]],
            mask: [vec![0; NONCE_LEN], vec![0; NONCE_LEN]],
            rounding: vec![0; NONCE_LEN],
            xi2: none(),
            eta: Vec::new(),
            masked: Vec::new(),
            eta_tag: zero,
            nonce_tag: [0; 9],
            commit_tag: [0; 9],
            eta_key: (zero, zero),
            nonce_mask: [0; 9],
            commit_mask: [0; 9],
        };
        let (dither, mask) = (vec![0; NONCE_LEN], vec![0; NONCE_LEN]);
        let other = Other { nonce: Vec::new(), commit: Vec::new(), tag: [0; 9], dither, mask };
        let mut psi = vec![8 * G; NONCE_LEN];
        assert!(response(&psi, &held, &other).is_some());
        psi[..2].fill(8 * G + 3);
        assert!(response(&psi, &held, &other).is_none());
    }
}
