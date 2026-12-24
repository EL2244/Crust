//! Stored keys, and their import from a stock key by a trusted dealer (specification, section 4).
//!
//! Party i stores the seeds k_j and the pieces s_j of the key for each j other than i, a pair key with each other
//! party, its own cookie key, the public key with t0, the digest kd, and its key tags: for each other party w, the
//! tags U with which it proves values of piece w to w (see [crate::tags]). The seed and piece that a party lacks, and
//! its pair key with itself, are held as zeros and an empty vector.
//!
//! Key generation can end before a late peer's part of a pair key came, so a flag marks each pair key that the party
//! lacks. It also has each of the two parties outside (i, w), the givers, give the key tags for w, and one of them may
//! lie or stay silent, so the party keeps the set of each giver apart (proofs/stateless-keygen.md, section 2). A
//! repair can change a pair key of key generation, so each has a public name ([pair_name]). A dealt key has none.
//!
//! A dealer that holds a stock key of ML-DSA-65 splits s = (s1, s2) into four pieces, uniform mod q, that sum to s,
//! and draws the seeds, pair keys and cookie keys from its own seed. kd is G' of the public key, t and a digest of all
//! these draws, so that dealings of one key under different seeds have different digests. The caller carries each
//! party's bytes on a private link, authenticated at both ends. [crate::keygen] needs no trusted party.
//!
//! Stored keys encode as the party's number (1 byte), kd (64 bytes), the four seeds and the four pair keys (32 bytes
//! each), the cookie key (32), the public key (1952), t0 (1536 values, each as 4096 - t0 in 2 bytes, little endian),
//! the three pieces that the party holds, in increasing order (2816 values below q, 3 bytes each, little endian), the
//! sets of key tags in increasing order of w, the lower giver's first (2816 tags of 27 bytes each), the four names
//! (64 bytes each), the marks (4 bytes), the version of the rules under which the key tags were made (4 bytes), and
//! G' of all these bytes (64), which decode checks, so that a bit that flips in storage is refused rather than used.
//! The marks are a byte with bit l set for each pair key that the party lacks, and a byte for each other party w that
//! says which sets for w are stored. Dealt keys lack nothing, hold one set for both givers of each w and have no
//! names, and they carry neither names nor marks.
use crate::Abort;
use crate::code::{self, same};
use crate::link::{NAME_BYTES, UNNAMED};
use crate::oracle::{Key, RULES, View, derive, prf, view, view_at};
use crate::params::{COMMIT_LEN, K, NONCE_LEN, PARTIES, PK_LEN, Q};
use crate::pieces::times_a;
use crate::tags::{self, LASTING, TAG_BYTES, Tag};
use mldsa::ring::{add, centre, sub};
use mldsa::sample::try_expand_a;
use mldsa::{MAX_K, Poly, PublicKey, Set, Stream};
use nunatak::params::TAG_ROWS;
use zeroize::{Zeroize, Zeroizing};

/// Coefficients of a piece of the key: s1, then s2.
pub const PIECE_LEN: usize = NONCE_LEN + COMMIT_LEN;
/// Bytes of a value below q.
const VALUE_BYTES: usize = 3;
/// Bytes of a value of t0.
const LOW_BYTES: usize = 2;
/// The place of the public key in the encoding, after the number, kd, the seeds, the pair keys and the cookie key.
const PK_AT: usize = 1 + 64 + 2 * PARTIES * 32 + 32;
/// The place of t0.
const T0_AT: usize = PK_AT + PK_LEN;
/// The place of the pieces.
const PIECES_AT: usize = T0_AT + LOW_BYTES * COMMIT_LEN;
/// The place of the key tags.
const TAGS_AT: usize = PIECES_AT + (PARTIES - 1) * VALUE_BYTES * PIECE_LEN;
/// Bytes of all the dealer's draws: four pieces with a seed and a cookie key each, and six pair keys.
const DRAWS_LEN: usize = PARTIES * (VALUE_BYTES * PIECE_LEN + 64) + 6 * 32;
/// Bytes of one set of key tags.
const SET_BYTES: usize = TAG_BYTES * LASTING;
/// Bytes of the names of the pair keys.
const NAMES: usize = PARTIES * NAME_BYTES;
/// Bytes of the marks: the flags of missing pair keys, then the form of the key tags for each other party.
const MARKS: usize = 4;
/// Bytes at the end: the version of the rules and the digest.
const TAIL: usize = 4 + 64;
/// Bytes of encoded stored keys in the short form, as a dealer gives them.
pub const ENCODED_LEN: usize = TAGS_AT + (PARTIES - 1) * SET_BYTES + TAIL;
/// Bytes of the longest encoding, for which encode takes room at once, so that no copy of the secrets is left behind.
const LONGEST: usize = ENCODED_LEN + (PARTIES - 1) * SET_BYTES + NAMES + MARKS;
/// The form of the key tags for one verifier when the party holds no set.
const NEITHER: u8 = 0;
/// The party holds the lower giver's set alone.
const LOWER: u8 = 1;
/// The party holds the higher giver's set alone.
const HIGHER: u8 = 2;
/// The party holds two sets that differ.
const BOTH: u8 = 3;
/// Both givers gave the same set, which is stored once.
const SHARED: u8 = 4;
/// The marks of keys that lack nothing, which the short form leaves out.
const WHOLE: [u8; MARKS] = [0, SHARED, SHARED, SHARED];

/// What one party stores between requests. Each secret lies on the heap, so that a move leaves no copy of it.
pub struct Keys {
    /// The party's number, below 4.
    pub me: usize,
    /// kd, the digest of the key generation, which labels every draw.
    pub kd: View,
    /// Seed k_j for each j other than me; seeds[me] is zero.
    pub seeds: Box<[Key; 4]>,
    /// The pair key shared with party l at place l; pair[me] is zero, and so is a key that the party lacks.
    pub pair: Box<[Key; 4]>,
    /// Whether the party lacks the pair key with party l; lacks[me] is false.
    pub lacks: [bool; 4],
    /// The public name of the pair key with party l, or [UNNAMED] where the party holds none and for all dealt keys.
    pub names: [View; 4],
    /// The key of this party's cookies.
    pub cookie: Box<Key>,
    /// Piece j of s for each j other than me: 2816 values mod q, s1's 1280 then s2's 1536. pieces[me] is empty.
    pub pieces: [Vec<u32>; 4],
    /// The public key, in the encoding of FIPS 204.
    pub pk: Vec<u8>,
    /// The public key, expanded. Its 64 KiB lie in a box, which keeps the frames that hold keys small.
    pub public: Box<PublicKey>,
    /// t0, the low part of t = 2^13 t1 + t0: 1536 values in (-2^12, 2^12].
    pub t0: Vec<i32>,
    /// At place [w][g], for each other party w and each giver g outside (me, w), the 2816 key tags U from g, at place
    /// 256 p + k, with which this party proves values of piece w to w while g deals. The place is empty if the party
    /// holds no set from g, and so is each other place.
    pub key_tags: [[Vec<Tag>; 4]; 4],
    /// The version of the rules under which the key tags were made, which the lasting keys read (tags::lasting).
    pub rules: u32,
}

impl Drop for Keys {
    fn drop(&mut self) {
        self.seeds.zeroize();
        self.pair.zeroize();
        self.cookie.zeroize();
        for j in 0..PARTIES {
            self.pieces[j].zeroize();
            for g in 0..PARTIES {
                self.key_tags[j][g].zeroize();
            }
        }
    }
}

impl Keys {
    /// tr, the hash of the public key.
    pub fn tr(&self) -> [u8; 64] {
        self.public.tr
    }

    /// The encoding that the module's header describes, which is wiped when it drops. Keys from [Keys::decode] have
    /// the shapes that it assumes.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(1 << 14, {
            let mut out = Vec::with_capacity(LONGEST);
            out.push(self.me as u8);
            out.extend_from_slice(&self.kd);
            for j in 0..PARTIES {
                out.extend_from_slice(&self.seeds[j]);
            }
            for j in 0..PARTIES {
                out.extend_from_slice(&self.pair[j]);
            }
            out.extend_from_slice(&*self.cookie);
            out.extend_from_slice(&self.pk);
            for i in 0..COMMIT_LEN {
                out.extend_from_slice(&((4096 - self.t0[i]) as u16).to_le_bytes());
            }
            for j in 0..PARTIES {
                if j != self.me {
                    put_values(&self.pieces[j], &mut out);
                }
            }
            self.put_key_tags(&mut out);
            out.extend_from_slice(&self.rules.to_le_bytes());
            let digest = stored_digest(self.rules, &out);
            out.extend_from_slice(&digest);
            Zeroizing::new(out)
        })
    }

    /// Appends the sets of key tags, then the names and the marks unless the keys have the short form.
    fn put_key_tags(&self, out: &mut Vec<u8>) {
        let me = self.me;
        let mut marks = [0u8; MARKS];
        let mut next = 1;
        for w in 0..PARTIES {
            marks[0] |= (self.lacks[w] as u8) << w;
            if w != me {
                let g = givers(me, w);
                marks[next] = form_of(&self.key_tags[w][g[0]], &self.key_tags[w][g[1]]);
                put_tags(&self.key_tags[w][g[0]], out);
                if marks[next] != SHARED {
                    put_tags(&self.key_tags[w][g[1]], out);
                }
                next += 1;
            }
        }
        if marks != WHOLE || self.names != [UNNAMED; 4] {
            for l in 0..PARTIES {
                out.extend_from_slice(&self.names[l]);
            }
            out.extend_from_slice(&marks);
        }
    }

    /// Stored keys from their encoding, or Abort::Key on a party's number above 3, marks out of their range, another
    /// length than the marks give, a digest that does not match, a value out of its range, a nonzero seed at the
    /// party's own place, a pair key or stored name that is not zero at its own place or under a flag or is zero
    /// elsewhere, a public key that does not expand, parts t1 and t0 that no t has (2^13 t1 + t0 outside [0, q) at a
    /// place), or a version above [RULES], whose draw of the lasting keys of tags this code does not know.
    pub fn decode(bytes: &[u8]) -> Result<Keys, Abort> {
        ct::wiped!(6 << 16, {
            if bytes.len() < TAGS_AT + NAMES + MARKS + TAIL || bytes[0] as usize >= PARTIES {
                return Err(Abort::Key);
            }
            let me = bytes[0] as usize;
            let marks = read_marks(bytes);
            let (names, named) = read_names(bytes, me, marks[0]);
            if !marks_fit(me, &marks, bytes.len()) || !named {
                return Err(Abort::Key);
            }
            // The digest is taken under the version that the keys store, so keys of an earlier version still load.
            let digest_at = bytes.len() - 64;
            let mut version = [0u8; 4];
            version.copy_from_slice(&bytes[digest_at - 4..digest_at]);
            ct::open_slice(&version);
            let rules = u32::from_le_bytes(version);
            if rules > RULES || !same(&stored_digest(rules, &bytes[..digest_at]), &bytes[digest_at..]) {
                return Err(Abort::Key);
            }
            // The public key, t0 and kd are public, though they are stored beside secrets.
            let pk = bytes[PK_AT..T0_AT].to_vec();
            ct::open_slice(&pk);
            let public = match PublicKey::expand(Set::MlDsa65, &pk) {
                Some(public) => public,
                None => return Err(Abort::Key),
            };
            let (t0, outside) = read_low(bytes);
            let no_t = t_outside(&pk, &t0);
            let mut keys = Keys {
                me,
                kd: [0; 64],
                seeds: Box::new([[0; 32]; 4]),
                pair: Box::new([[0; 32]; 4]),
                lacks: [false; 4],
                names,
                cookie: Box::new([0; 32]),
                pieces: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
                pk,
                public: Box::new(public),
                t0,
                key_tags: no_key_tags(),
                rules,
            };
            let bad = keys.read_secrets(bytes, &marks) | keys.read_key_tags(bytes, &marks);
            if outside != 0 || no_t != 0 || ct::open(bad) != 0 {
                return Err(Abort::Key);
            }
            Ok(keys)
        })
    }

    /// Reads kd, the seeds, the keys and the pieces, and gives a flag that is nonzero if a value is out of its range,
    /// the party's own seed is not zero, or a pair key is not zero exactly where the party holds none. No branch
    /// depends on a secret.
    fn read_secrets(&mut self, bytes: &[u8], marks: &[u8; MARKS]) -> u32 {
        let me = self.me;
        self.kd.copy_from_slice(&bytes[1..65]);
        ct::open_slice(&self.kd);
        for j in 0..PARTIES {
            self.seeds[j].copy_from_slice(&bytes[65 + 32 * j..97 + 32 * j]);
            self.pair[j].copy_from_slice(&bytes[193 + 32 * j..225 + 32 * j]);
        }
        self.cookie.copy_from_slice(&bytes[321..PK_AT]);
        let mut bad = nonzero(&self.seeds[me]);
        for l in 0..PARTIES {
            self.lacks[l] = (marks[0] >> l) & 1 == 1;
            let held = l != me && !self.lacks[l];
            bad |= nonzero(&self.pair[l]) ^ held as u32;
        }
        let mut at = PIECES_AT;
        for j in 0..PARTIES {
            if j != me {
                let (piece, out) = read_values(bytes, at, PIECE_LEN);
                self.pieces[j] = piece;
                bad |= out;
                at += VALUE_BYTES * PIECE_LEN;
            }
        }
        bad
    }

    /// Reads the sets of key tags that the marks name, and gives a flag that is nonzero if a value is q or more.
    fn read_key_tags(&mut self, bytes: &[u8], marks: &[u8; MARKS]) -> u32 {
        let me = self.me;
        let (mut at, mut next, mut bad) = (TAGS_AT, 1, 0);
        for w in 0..PARTIES {
            if w != me {
                let g = givers(me, w);
                let (lower, higher, out) = read_sets(bytes, at, marks[next]);
                self.key_tags[w][g[0]] = lower;
                self.key_tags[w][g[1]] = higher;
                bad |= out;
                at += SET_BYTES * sets_in(marks[next]);
                next += 1;
            }
        }
        bad
    }
}

/// The two givers of the key tags for w to p: the parties outside (p, w), lower first.
pub fn givers(p: usize, w: usize) -> [usize; 2] {
    let mut out = [0usize; 2];
    let mut n = 0;
    for g in 0..PARTIES {
        if g != p && g != w && n < 2 {
            out[n] = g;
            n += 1;
        }
    }
    out
}

/// The public name of the pair key that key generation makes from kd_0 and the parts of the lower and the higher
/// party: G' of the same values under a purpose of its own.
pub fn pair_name(kd0: &View, lower: &Key, higher: &Key) -> View {
    let mut input = Vec::with_capacity(128);
    code::fixed(&mut input, kd0);
    code::fixed(&mut input, lower);
    code::fixed(&mut input, higher);
    let name = view(b"pair-name", &input);
    input.zeroize();
    ct::open_slice(&name);
    name
}

/// No set from any giver, for one verifier.
fn no_sets() -> [Vec<Tag>; 4] {
    [Vec::new(), Vec::new(), Vec::new(), Vec::new()]
}

/// No key tags at all, from which stored keys are filled.
pub fn no_key_tags() -> [[Vec<Tag>; 4]; 4] {
    [no_sets(), no_sets(), no_sets(), no_sets()]
}

/// The form of the key tags for one verifier, from the sets of its lower and higher giver.
fn form_of(lower: &[Tag], higher: &[Tag]) -> u8 {
    if lower.is_empty() {
        if higher.is_empty() { NEITHER } else { HIGHER }
    } else if higher.is_empty() {
        LOWER
    } else if alike(lower, higher) {
        SHARED
    } else {
        BOTH
    }
}

/// Whether two sets of key tags are equal, with no branch on their values. The verdict is public, since a party asks
/// for both sets when they differ.
fn alike(a: &[Tag], b: &[Tag]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut d = 0u32;
    for k in 0..a.len() {
        for r in 0..TAG_ROWS {
            d |= a[k][r] ^ b[k][r];
        }
    }
    ct::open((d | 0u32.wrapping_sub(d)) >> 31) == 0
}

/// The number of sets that a form stores.
fn sets_in(form: u8) -> usize {
    if form == NEITHER {
        0
    } else if form == BOTH {
        2
    } else {
        1
    }
}

/// The marks before the version, or those of whole keys at the length of the short form, which no other keys have.
/// Which pair keys and sets a party holds is public, since its refusals show it.
fn read_marks(bytes: &[u8]) -> [u8; MARKS] {
    if bytes.len() == ENCODED_LEN {
        return WHOLE;
    }
    let at = bytes.len() - TAIL - MARKS;
    let mut marks = [0u8; MARKS];
    marks.copy_from_slice(&bytes[at..at + MARKS]);
    ct::open_slice(&marks);
    marks
}

/// The names before the marks, and whether the pair keys that the flags leave held, and no others, have one. The
/// short form has no names. Names are public.
fn read_names(bytes: &[u8], me: usize, flags: u8) -> ([View; 4], bool) {
    let mut names = [UNNAMED; 4];
    if bytes.len() == ENCODED_LEN {
        return (names, true);
    }
    let at = bytes.len() - TAIL - MARKS - NAMES;
    let mut fit = true;
    for l in 0..PARTIES {
        names[l].copy_from_slice(&bytes[at + NAME_BYTES * l..at + NAME_BYTES * (l + 1)]);
        ct::open_slice(&names[l]);
        let held = l != me && (flags >> l) & 1 == 0;
        fit = fit && held == (names[l] != UNNAMED);
    }
    (names, fit)
}

/// Whether the flags name other parties alone, each form is known, and the sets that the forms name fill the length.
fn marks_fit(me: usize, marks: &[u8; MARKS], len: usize) -> bool {
    let mut fit = marks[0] < 16 && (marks[0] >> me) & 1 == 0;
    let mut sets = 0;
    for k in 1..MARKS {
        fit = fit && marks[k] <= SHARED;
        sets += sets_in(marks[k]);
    }
    fit && (len == ENCODED_LEN || len == TAGS_AT + SET_BYTES * sets + NAMES + MARKS + TAIL)
}

/// The lower and the higher giver's sets under a form, from place at, and a flag that is 1 if a value is q or more.
fn read_sets(bytes: &[u8], at: usize, form: u8) -> (Vec<Tag>, Vec<Tag>, u32) {
    if form == NEITHER {
        return (Vec::new(), Vec::new(), 0);
    }
    let (first, bad) = read_tags(bytes, at);
    if form == LOWER {
        (first, Vec::new(), bad)
    } else if form == HIGHER {
        (Vec::new(), first, bad)
    } else if form == SHARED {
        (first.clone(), first, bad)
    } else {
        let (second, out) = read_tags(bytes, at + SET_BYTES);
        (first, second, bad | out)
    }
}

/// G' of the stored bytes before the digest, under the version of the rules that they store.
fn stored_digest(rules: u32, bytes: &[u8]) -> View {
    view_at(rules, b"stored-keys", bytes)
}

/// Appends values below q, 3 bytes each, little endian.
fn put_values(v: &[u32], out: &mut Vec<u8>) {
    for i in 0..v.len() {
        out.extend_from_slice(&v[i].to_le_bytes()[..VALUE_BYTES]);
    }
}

/// Appends tags, 27 bytes each.
pub(crate) fn put_tags(t: &[Tag], out: &mut Vec<u8>) {
    for i in 0..t.len() {
        tags::encode(&t[i], out);
    }
}

/// The value of 3 bytes from place at, little endian.
fn value_at(bytes: &[u8], at: usize) -> u32 {
    bytes[at] as u32 | (bytes[at + 1] as u32) << 8 | (bytes[at + 2] as u32) << 16
}

/// count values of 3 bytes from place at, and a flag that is 1 if one is q or more.
fn read_values(bytes: &[u8], at: usize, count: usize) -> (Vec<u32>, u32) {
    let mut v = Vec::with_capacity(count);
    let mut out = 0;
    for i in 0..count {
        let x = value_at(bytes, at + VALUE_BYTES * i);
        out |= 1 ^ below(x, Q);
        v.push(x);
    }
    (v, out)
}

/// The 2816 tags from place at, and a flag that is 1 if a value is q or more.
fn read_tags(bytes: &[u8], at: usize) -> (Vec<Tag>, u32) {
    let mut tags = Vec::with_capacity(LASTING);
    let mut out = 0;
    for k in 0..LASTING {
        let mut t = [0; TAG_ROWS];
        for r in 0..TAG_ROWS {
            t[r] = value_at(bytes, at + TAG_BYTES * k + VALUE_BYTES * r);
            out |= 1 ^ below(t[r], Q);
        }
        tags.push(t);
    }
    (tags, out)
}

/// t0 from its place, and a flag that is 1 if a value lies outside (-2^12, 2^12]. t0 is public.
fn read_low(bytes: &[u8]) -> (Vec<i32>, u32) {
    let mut t0 = vec![0; COMMIT_LEN];
    let mut outside = 0u32;
    for i in 0..COMMIT_LEN {
        let v = ct::open(bytes[T0_AT + 2 * i] as u32 | (bytes[T0_AT + 2 * i + 1] as u32) << 8);
        outside |= 1 ^ below(v, 8192);
        // v is below 2^16, so the difference taken modulo 2^32 is 4096 - v in two's complement.
        t0[i] = 4096u32.wrapping_sub(v) as i32;
    }
    (t0, outside)
}

/// t1 at place i of a public key: the 10 bits from bit 10 i after the 32 bytes of rho, as pkEncode of FIPS 204 packs
/// them.
fn t1_at(pk: &[u8], i: usize) -> u32 {
    let bit = 10 * i;
    let at = 32 + bit / 8;
    let pair = pk[at] as u32 | (pk[at + 1] as u32) << 8;
    (pair >> (bit % 8)) & 1023
}

/// A flag that is 1 unless 0 <= 2^13 t1 + t0 < q at each place: the parts of every t mod q lie so, and parts that do
/// not belong to no key. t1 and t0 are public.
fn t_outside(pk: &[u8], t0: &[i32]) -> u32 {
    let mut out = 0u32;
    for i in 0..COMMIT_LEN {
        // t + 4096, below 2^24 for each t0 that read_low lets through; a t0 that it refuses may wrap here.
        let shifted = (t1_at(pk, i) << 13).wrapping_add(t0[i].wrapping_add(4096) as u32);
        out |= below(shifted, 4096) | (1 ^ below(shifted, Q + 4096));
    }
    out
}

/// 1 if a < b, and else 0, for numbers below 2^31.
fn below(a: u32, b: u32) -> u32 {
    a.wrapping_sub(b) >> 31
}

/// 1 if a key is not all zeros, and else 0, with no branch on its bytes.
fn nonzero(key: &Key) -> u32 {
    let mut any = 0u32;
    for i in 0..32 {
        any |= key[i] as u32;
    }
    (0u32.wrapping_sub(any)) >> 31
}

/// What the dealer draws: four pieces of s, four seeds, a pair key for each pair and a cookie key for each party.
struct Dealing {
    pieces: [Vec<u32>; 4],
    seeds: [Key; 4],
    pair: [[Key; 4]; 4],
    cookies: [Key; 4],
}

impl Drop for Dealing {
    fn drop(&mut self) {
        for j in 0..PARTIES {
            self.pieces[j].zeroize();
        }
        self.seeds.zeroize();
        self.pair.zeroize();
        self.cookies.zeroize();
    }
}

/// 32 bytes of a stream.
fn key_from(stream: &mut Stream) -> Key {
    let mut k = [0; 32];
    stream.squeeze(&mut k);
    k
}

impl Dealing {
    /// Draws everything from the dealer's seed and tr: pieces 0 to 2 uniform mod q and piece 3 the rest of s, then the
    /// seeds, the pair keys of (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), and the cookie keys.
    fn draw(seed: &[u8; 32], tr: &[u8; 64], s: &[u32]) -> Dealing {
        // The dealing reads tr, so that one dealer's seed used for two keys gives two unrelated dealings.
        let mut stream = prf(seed, b"dealing", tr);
        let mut d = Dealing {
            pieces: [vec![0; PIECE_LEN], vec![0; PIECE_LEN], vec![0; PIECE_LEN], vec![0; PIECE_LEN]],
            seeds: [[0; 32]; 4],
            pair: [[[0; 32]; 4]; 4],
            cookies: [[0; 32]; 4],
        };
        for j in 0..PARTIES - 1 {
            nunatak::draw::uniform(&mut stream, &mut d.pieces[j]);
        }
        for i in 0..PIECE_LEN {
            d.pieces[3][i] = sub(sub(sub(s[i], d.pieces[0][i]), d.pieces[1][i]), d.pieces[2][i]);
        }
        for j in 0..PARTIES {
            d.seeds[j] = key_from(&mut stream);
        }
        for i in 0..PARTIES {
            for l in i + 1..PARTIES {
                d.pair[i][l] = key_from(&mut stream);
                d.pair[l][i] = d.pair[i][l];
            }
        }
        for j in 0..PARTIES {
            d.cookies[j] = key_from(&mut stream);
        }
        d
    }

    /// G' of all draws, which kd covers. The input has its full size from the start, so that no part of it is left
    /// behind in a block that it outgrew.
    fn digest(&self) -> View {
        let mut input = Vec::with_capacity(DRAWS_LEN);
        for j in 0..PARTIES {
            let mut bytes = Vec::with_capacity(VALUE_BYTES * PIECE_LEN);
            put_values(&self.pieces[j], &mut bytes);
            code::fixed(&mut input, &bytes);
            code::fixed(&mut input, &self.seeds[j]);
            code::fixed(&mut input, &self.cookies[j]);
            bytes.zeroize();
            for l in j + 1..PARTIES {
                code::fixed(&mut input, &self.pair[j][l]);
            }
        }
        let digest = view(b"dealer-draws", &input);
        input.zeroize();
        digest
    }

    /// Party me's stored keys. Its key tags for w come from seed k_me, which only the dealer and the others hold, and
    /// stand for both givers.
    fn keys(&self, me: usize, kd: &View, pk: &[u8], public: &PublicKey, t0: &[i32]) -> Keys {
        let mut keys = Keys {
            me,
            kd: *kd,
            seeds: Box::new(self.seeds),
            pair: Box::new(self.pair[me]),
            lacks: [false; 4],
            names: [UNNAMED; 4],
            cookie: Box::new(self.cookies[me]),
            pieces: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
            pk: pk.to_vec(),
            public: Box::new(public.clone()),
            t0: t0.to_vec(),
            key_tags: no_key_tags(),
            rules: RULES,
        };
        keys.seeds[me] = [0; 32];
        for w in 0..PARTIES {
            if w != me {
                keys.pieces[w] = self.pieces[w].clone();
                let (chi, mut masks) = tags::lasting(&self.seeds[me], kd, RULES, w);
                let set = tags::key_tags(&chi, &masks, &self.pieces[w]);
                masks.zeroize();
                let g = givers(me, w);
                keys.key_tags[w][g[0]] = set.clone();
                keys.key_tags[w][g[1]] = set;
            }
        }
        keys
    }
}

/// s1 then s2 of a secret key, as 2816 values mod q.
fn whole(parts: &mldsa::encode::SecretParts) -> Vec<u32> {
    let mut s = vec![0; PIECE_LEN];
    for i in 0..NONCE_LEN {
        s[i] = parts.s1[i / 256][i % 256];
    }
    for i in 0..COMMIT_LEN {
        s[NONCE_LEN + i] = parts.s2[i / 256][i % 256];
    }
    s
}

/// 1 unless each value of s lies in [-4, 4] mod q.
fn long(s: &[u32]) -> u32 {
    let mut outside = 0u32;
    for i in 0..s.len() {
        outside |= (add(s[i], 4) + 0x7fff_fff7) >> 31;
    }
    outside
}

/// t = A s1 + s2 mod q, as polynomials.
fn public_vector(rho: &[u8; 32], s: &[u32]) -> ([Poly; MAX_K], bool) {
    let (a, expanded) = try_expand_a(Set::MlDsa65, rho);
    let mut product = times_a(&a, &s[..NONCE_LEN]);
    let mut t = [[0; 256]; MAX_K];
    for i in 0..COMMIT_LEN {
        t[i / 256][i % 256] = add(product[i], s[NONCE_LEN + i]);
    }
    product.zeroize();
    (t, expanded)
}

/// 1 unless two vectors of polynomials are equal in their first k rows, with no branch on their values.
fn differ(a: &[Poly], b: &[Poly]) -> u32 {
    let mut d = 0u32;
    for r in 0..K {
        for j in 0..256 {
            d |= a[r][j] ^ b[r][j];
        }
    }
    (0u32.wrapping_sub(d)) >> 31
}

/// The bytes of t, 4 bytes a value, little endian, which kd covers.
fn t_bytes(t: &[Poly]) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 * COMMIT_LEN);
    for r in 0..K {
        for j in 0..256 {
            out.extend_from_slice(&t[r][j].to_le_bytes());
        }
    }
    out
}

/// Whether these bytes are all zero, as a store that was torn may leave them. The verdict is opened.
fn blank(x: &[u8]) -> bool {
    let mut acc = 0u8;
    for i in 0..x.len() {
        acc |= x[i];
    }
    ct::open(acc == 0)
}

/// The four parties' encoded keys, each wiped when it drops.
pub type Dealt = [Zeroizing<Vec<u8>>; 4];

/// The trusted dealer: splits a stock secret key of ML-DSA-65 (the encoding of FIPS 204) with randomness from seed,
/// and gives the four parties' encoded keys. Abort::Key if sk has another length, a coefficient of s lies outside
/// [-4, 4], the key's tr or t0 is not what s and rho give, or the seed is all zero.
pub fn import(sk: &[u8], seed: &[u8; 32]) -> Result<Dealt, Abort> {
    ct::wiped!(3 << 17, {
        if sk.len() != Set::MlDsa65.sk_len() {
            return Err(Abort::Key);
        }
        if blank(seed) {
            return Err(Abort::Key);
        }
        let mut parts = mldsa::encode::sk_decode(Set::MlDsa65, sk);
        let mut s = whole(&parts);
        let (t, expanded) = public_vector(&parts.rho, &s);
        let mut low = t;
        let mut pk = vec![0; PK_LEN];
        mldsa::sign::split_public(Set::MlDsa65, &parts.rho, &mut low, &mut pk);
        ct::open_slice(&pk);
        ct::open_slice(&parts.tr);
        let bad = long(&s) | differ(&low, &parts.t0);
        parts.s1.zeroize();
        parts.s2.zeroize();
        parts.key.zeroize();
        let public = PublicKey::expand(Set::MlDsa65, &pk);
        if ct::open(bad) != 0 || !expanded || mldsa::hash::tr(&pk) != parts.tr || public.is_none() {
            s.zeroize();
            return Err(Abort::Key);
        }
        let mut t0 = vec![0; COMMIT_LEN];
        for i in 0..COMMIT_LEN {
            t0[i] = centre(low[i / 256][i % 256]);
        }
        let deal = Dealing::draw(seed, &parts.tr, &s);
        s.zeroize();
        let mut input = Vec::new();
        code::fixed(&mut input, &pk);
        code::fixed(&mut input, &t_bytes(&t));
        code::fixed(&mut input, &deal.digest());
        let kd = view(b"key-digest", &input);
        deal_out(&deal, &kd, &pk, public, &t0)
    })
}

/// Each party's encoded keys.
fn deal_out(
    deal: &Dealing,
    kd: &View,
    pk: &[u8],
    public: Option<PublicKey>,
    t0: &[i32],
) -> Result<Dealt, Abort> {
    match public {
        Some(public) => {
            let mut out = [
                Zeroizing::new(Vec::new()),
                Zeroizing::new(Vec::new()),
                Zeroizing::new(Vec::new()),
                Zeroizing::new(Vec::new()),
            ];
            for me in 0..PARTIES {
                out[me] = deal.keys(me, kd, pk, &public, t0).encode();
            }
            Ok(out)
        }
        None => Err(Abort::Key),
    }
}

/// A stock key (ML-DSA.KeyGen_internal of FIPS 204 on Key(seed; "stock-key")), then [import] under the dealer's seed
/// Key(seed; "dealer"): the public key and the four parties' encoded keys. The seed is used only as a key.
/// Abort::Key if it is all zero.
pub fn generate(seed: &[u8; 32]) -> Result<(Vec<u8>, Dealt), Abort> {
    ct::wiped!(3 << 17, {
        if blank(seed) {
            return Err(Abort::Key);
        }
        let mut pk = vec![0; PK_LEN];
        let mut sk = vec![0; Set::MlDsa65.sk_len()];
        // The seed serves as a key alone: the stock key's seed and the dealer's are drawn from it apart.
        let mut stock = derive(seed, b"stock-key", &[]);
        let made = mldsa::keygen(Set::MlDsa65, &stock, &mut pk, &mut sk);
        stock.zeroize();
        if !made {
            sk.zeroize();
            return Err(Abort::Key);
        }
        let mut dealer = derive(seed, b"dealer", &[]);
        let keys = import(&sk, &dealer);
        sk.zeroize();
        dealer.zeroize();
        match keys {
            Ok(keys) => Ok((pk, keys)),
            Err(e) => Err(e),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::encode::{SecretParts, sk_decode, sk_encode};
    use mldsa::ring::from_signed;

    const SEED: [u8; 32] = [3; 32];

    /// The stock key pair that generate makes from this seed, and whose secret key it splits.
    fn stock(seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let mut pk = vec![0; PK_LEN];
        let mut sk = vec![0; Set::MlDsa65.sk_len()];
        assert!(mldsa::keygen(Set::MlDsa65, &derive(seed, b"stock-key", &[]), &mut pk, &mut sk));
        (pk, sk)
    }

    fn all(encoded: &Dealt) -> [Keys; 4] {
        [
            Keys::decode(&encoded[0]).unwrap(),
            Keys::decode(&encoded[1]).unwrap(),
            Keys::decode(&encoded[2]).unwrap(),
            Keys::decode(&encoded[3]).unwrap(),
        ]
    }

    #[test]
    fn dealt_keys_decode_to_their_encoding_and_agree_with_the_stock_key() {
        let (pk, encoded) = generate(&SEED).unwrap();
        let (stock_pk, sk) = stock(&SEED);
        assert_eq!(pk, stock_pk);
        let keys = all(&encoded);
        let parts = sk_decode(Set::MlDsa65, &sk);
        let s = whole(&parts);
        for i in 0..PARTIES {
            let k = &keys[i];
            assert_eq!(encoded[i].len(), ENCODED_LEN);
            assert_eq!(k.encode(), encoded[i], "party {i}");
            assert_eq!((k.me, k.kd, &k.pk, k.tr()), (i, keys[0].kd, &pk, parts.tr));
            assert_eq!((k.seeds[i], k.pair[i], k.pieces[i].len()), ([0; 32], [0; 32], 0));
            assert_eq!((k.lacks, k.names), ([false; 4], [UNNAMED; 4]));
            for c in 0..COMMIT_LEN {
                assert_eq!(from_signed(k.t0[c]), parts.t0[c / 256][c % 256]);
            }
            for l in 0..PARTIES {
                if l != i {
                    assert_eq!(k.pair[l], keys[l].pair[i]);
                    assert_ne!(k.pair[l], [0; 32]);
                    assert_ne!(k.cookie, keys[l].cookie);
                }
            }
        }
        // Seed j and piece j are held by the three parties other than j, alike, and the pieces sum to s.
        for j in 0..PARTIES {
            for i in 0..PARTIES {
                if i != j {
                    assert_eq!(keys[i].seeds[j], keys[(j + 1) % 4].seeds[j]);
                    assert_eq!(keys[i].pieces[j], keys[(j + 1) % 4].pieces[j]);
                }
            }
        }
        for c in 0..PIECE_LEN {
            let mut sum = 0;
            for j in 0..PARTIES {
                sum = add(sum, keys[(j + 1) % 4].pieces[j][c]);
            }
            assert_eq!(sum, s[c], "coefficient {c}");
        }
        // Party me's key tags for w are the tags of piece w under seed k_me, which party me lacks, at the place of
        // each giver, and no other place holds a set.
        for me in 0..PARTIES {
            for w in 0..PARTIES {
                for g in 0..PARTIES {
                    if w != me && g != me && g != w {
                        let seed = keys[(me + 1) % 4].seeds[me];
                        let (chi, masks) = tags::lasting(&seed, &keys[0].kd, RULES, w);
                        let truth = tags::key_tags(&chi, &masks, &keys[me].pieces[w]);
                        assert!(keys[me].key_tags[w][g] == truth, "{me} {w} {g}");
                    } else {
                        assert!(keys[me].key_tags[w][g].is_empty(), "{me} {w} {g}");
                    }
                }
            }
        }
    }

    #[test]
    fn dealt_keys_keep_the_bytes_that_they_had_before_the_marks() {
        let (_, encoded) = generate(&SEED).unwrap();
        assert_eq!(encoded[2].len(), 258_885);
        assert_eq!(encoded[2][258_885 - 64..258_885 - 56], [250, 103, 8, 146, 86, 169, 190, 226]);
    }

    #[test]
    fn a_second_dealing_of_one_key_has_another_digest() {
        let (_, sk) = stock(&SEED);
        let one = Keys::decode(&import(&sk, &[1; 32]).unwrap()[0]).unwrap();
        let two = Keys::decode(&import(&sk, &[2; 32]).unwrap()[0]).unwrap();
        assert_ne!(one.kd, two.kd);
        assert_ne!(one.seeds[1], two.seeds[1]);
        assert_eq!(one.pk, two.pk);
    }

    #[test]
    fn parts_of_t_that_no_t_has_are_refused_beside_parts_that_one_has() {
        // t1 = 0 with t0 = -1, and t1 = 1023 with t0 = 1, lie outside [0, q); t0 = 0 lies inside with either.
        let mut pk = vec![0u8; PK_LEN];
        let mut t0 = vec![0i32; COMMIT_LEN];
        assert_eq!(t_outside(&pk, &t0), 0);
        t0[700] = -1;
        assert_eq!(t_outside(&pk, &t0), 1);
        for b in 32..PK_LEN {
            pk[b] = 0xff;
        }
        t0[700] = 0;
        assert_eq!(t_outside(&pk, &t0), 0);
        t0[700] = 1;
        assert_eq!(t_outside(&pk, &t0), 1);
        t0[700] = -4095;
        assert_eq!(t_outside(&pk, &t0), 0);
        // In stored keys: t1 = 0 with t0 = -1, and t1 = 1023 with t0 = 1 (so that t reaches q), are refused, and
        // t0 = 0 with either is taken, at the first and last places and at places whose t1 starts 2 or 4 bits into
        // a byte.
        let (_, encoded) = generate(&SEED).unwrap();
        for place in [0usize, 1, 701, 702, 1535] {
            for (t1, t0, taken) in [(0u32, -1i32, false), (0, 0, true), (1023, 1, false), (1023, 0, true)] {
                let mut bytes = encoded[1].clone();
                put_t1(&mut bytes, place, t1);
                let stored = (4096 - t0) as u16;
                bytes[T0_AT + 2 * place..T0_AT + 2 * place + 2].copy_from_slice(&stored.to_le_bytes());
                reseal(&mut bytes);
                assert_eq!(Keys::decode(&bytes).is_ok(), taken, "place {place}, t1 {t1}, t0 {t0}");
            }
        }
    }

    /// Writes t1 at place i of the stored public key: its 10 bits from bit 10 i after rho.
    fn put_t1(bytes: &mut [u8], i: usize, t1: u32) {
        for b in 0..10 {
            let bit = 10 * i + b;
            let at = PK_AT + 32 + bit / 8;
            let mask = 1u8 << (bit % 8);
            if (t1 >> b) & 1 == 1 {
                bytes[at] |= mask;
            } else {
                bytes[at] &= !mask;
            }
        }
    }

    /// The digest of altered bytes made anew, so that a test reaches the checks behind it.
    fn reseal(bytes: &mut [u8]) {
        let at = bytes.len() - 64;
        let mut version = [0u8; 4];
        version.copy_from_slice(&bytes[at - 4..at]);
        let digest = stored_digest(u32::from_le_bytes(version), &bytes[..at]);
        bytes[at..].copy_from_slice(&digest);
    }

    #[test]
    fn one_flipped_bit_anywhere_in_stored_keys_is_refused() {
        let (_, encoded) = generate(&SEED).unwrap();
        // The short form and the long one: each byte before the public key and from the names on, and a sample between.
        for good in [encoded[2].clone(), named(&encoded[2]).encode()] {
            assert!(Keys::decode(&good).is_ok());
            let end = good.len() - NAMES - MARKS - TAIL;
            for at in (0..PK_AT).chain((PK_AT..end).step_by(997)).chain(end..good.len()) {
                let mut b = good.clone();
                b[at] ^= 0x10;
                assert!(refused(&b), "place {at}");
            }
        }
    }

    #[test]
    fn one_dealers_seed_on_two_keys_gives_unrelated_dealings() {
        let (_, one) = stock(&SEED);
        let (_, two) = stock(&[4; 32]);
        let a = Keys::decode(&import(&one, &[7; 32]).unwrap()[0]).unwrap();
        let b = Keys::decode(&import(&two, &[7; 32]).unwrap()[0]).unwrap();
        assert_ne!(a.seeds[1], b.seeds[1]);
        assert_ne!(a.pieces[1], b.pieces[1]);
        assert_ne!(a.pair[2], b.pair[2]);
    }

    /// Whether decode refuses the bytes with Abort::Key.
    fn refused(bytes: &[u8]) -> bool {
        matches!(Keys::decode(bytes), Err(Abort::Key))
    }

    #[test]
    fn decode_refuses_bad_lengths_and_values_and_never_panics() {
        let (_, encoded) = generate(&SEED).unwrap();
        let good = &encoded[1];
        assert!(Keys::decode(good).is_ok());
        for n in [0, 1, PK_AT, TAGS_AT, TAGS_AT + NAMES + MARKS + TAIL, ENCODED_LEN / 2, ENCODED_LEN - 1] {
            assert!(refused(&good[..n]), "length {n}");
        }
        let mut long = good.clone();
        long.push(0);
        assert!(refused(&long));
        // Each change has a counterpart that stays in range and decodes.
        let cases: [(usize, &[u8], &[u8]); 6] = [
            (0, &[4], &[1]),
            (0, &[255], &[1]),
            (PIECES_AT + 3 * 100, &[0x01, 0xe0, 0x7f], &[0x00, 0xe0, 0x7f]),
            (TAGS_AT + 27 * 2815 + 3 * 8, &[0x01, 0xe0, 0x7f], &[0x00, 0xe0, 0x7f]),
            (T0_AT + 2 * 1535, &[0x00, 0x20], &[0xff, 0x1f]),
            (65 + 32, &[1], &[0]),
        ];
        for (at, bad, fine) in cases {
            let mut b = good.clone();
            b[at..at + bad.len()].copy_from_slice(bad);
            reseal(&mut b);
            assert!(refused(&b), "place {at}");
            b[at..at + fine.len()].copy_from_slice(fine);
            assert!(refused(&b), "place {at}, digest");
            reseal(&mut b);
            assert!(Keys::decode(&b).is_ok(), "counterpart at {at}");
        }
        let mut own_pair = good.clone();
        own_pair[193 + 32 + 31] = 0x80;
        reseal(&mut own_pair);
        assert!(refused(&own_pair));
        // Bytes of the right length from a stream: number and version are kept in range, and the values are not.
        let mut noise = vec![0; ENCODED_LEN];
        prf(&[9; 32], b"test", &[]).squeeze(&mut noise);
        noise[0] = 2;
        noise[ENCODED_LEN - TAIL..ENCODED_LEN - 64].copy_from_slice(&RULES.to_le_bytes());
        reseal(&mut noise);
        assert!(refused(&noise));
    }

    /// Dealt keys with a name on each pair key, as keys from key generation have.
    fn named(encoded: &[u8]) -> Keys {
        let mut k = Keys::decode(encoded).unwrap();
        for l in 0..PARTIES {
            if l != k.me {
                k.names[l] = pair_name(&k.kd, &k.pair[l], &k.pair[l]);
            }
        }
        k
    }

    #[test]
    fn a_stored_name_stands_exactly_beside_a_held_pair_key() {
        let (_, encoded) = generate(&SEED).unwrap();
        let whole = named(&encoded[1]);
        let bytes = whole.encode();
        assert_eq!(bytes.len(), ENCODED_LEN + NAMES + MARKS);
        assert_eq!(Keys::decode(&bytes).unwrap().names, whole.names);
        // No name on a held key, a name at the party's own place, and a name under a flag, then the flag with none.
        let mut k = named(&encoded[1]);
        k.names[3] = UNNAMED;
        assert!(refused(&k.encode()));
        let mut k = named(&encoded[1]);
        k.names[1] = [1; 64];
        assert!(refused(&k.encode()));
        let mut k = named(&encoded[1]);
        (k.pair[3], k.lacks[3]) = ([0; 32], true);
        assert!(refused(&k.encode()));
        k.names[3] = UNNAMED;
        assert_eq!(Keys::decode(&k.encode()).unwrap().names, k.names);
    }

    #[test]
    fn keys_with_no_name_keep_their_marks() {
        let (_, encoded) = generate(&SEED).unwrap();
        // One giver's set must not come back as the set of both, and held keys need names in the long form.
        let mut k = Keys::decode(&encoded[1]).unwrap();
        k.key_tags[0][3].clear();
        assert!(refused(&k.encode()));
        // A party that lacks each pair key has no name to store, and its flags come back.
        (*k.pair, k.lacks) = ([[0; 32]; 4], [true, false, true, true]);
        let back = Keys::decode(&k.encode()).unwrap();
        assert_eq!((back.lacks, back.key_tags[0][3].len()), (k.lacks, 0));
    }

    #[test]
    fn a_name_reads_the_digest_and_both_parts_in_order() {
        let name = pair_name(&[1; 64], &[2; 32], &[3; 32]);
        assert_eq!(name, pair_name(&[1; 64], &[2; 32], &[3; 32]));
        assert_ne!(name, pair_name(&[9; 64], &[2; 32], &[3; 32]));
        assert_ne!(name, pair_name(&[1; 64], &[9; 32], &[3; 32]));
        assert_ne!(name, pair_name(&[1; 64], &[2; 32], &[9; 32]));
        assert_ne!(name, pair_name(&[1; 64], &[3; 32], &[2; 32]));
    }

    #[test]
    fn marks_out_of_range_or_against_the_length_are_refused() {
        let (_, encoded) = generate(&SEED).unwrap();
        let mut k = named(&encoded[1]);
        k.key_tags[0][3].clear();
        let good = k.encode();
        let at = ENCODED_LEN - TAIL + NAMES;
        assert_eq!(good.len(), at + MARKS + TAIL);
        assert_eq!(good[at..at + MARKS], [0, LOWER, SHARED, SHARED]);
        // A flag above party 3, a flag at the party's own place, an unknown form, and two forms of another length.
        // Each has a counterpart of the same length that decodes.
        let cases = [(0, 16, 0), (0, 2, 0), (2, SHARED + 1, LOWER), (2, BOTH, HIGHER), (3, NEITHER, LOWER)];
        for (k, bad, fine) in cases {
            let mut b = good.clone();
            b[at + k] = bad;
            reseal(&mut b);
            assert!(refused(&b), "mark {k}, value {bad}");
            b[at + k] = fine;
            reseal(&mut b);
            assert!(Keys::decode(&b).is_ok(), "counterpart of mark {k}, value {bad}");
        }
    }

    #[test]
    fn a_value_out_of_range_in_a_second_set_is_refused() {
        let (_, encoded) = generate(&SEED).unwrap();
        let mut k = named(&encoded[1]);
        k.key_tags[0][3][0][0] = add(k.key_tags[0][3][0][0], 1);
        let good = k.encode();
        assert_eq!(good.len(), ENCODED_LEN + SET_BYTES + NAMES + MARKS);
        assert_eq!(good[good.len() - TAIL - 3], BOTH);
        let at = TAGS_AT + SET_BYTES + 27 * 2815 + 3 * 8;
        for (value, fits) in [([0x01, 0xe0, 0x7f], false), ([0x00, 0xe0, 0x7f], true)] {
            let mut b = good.clone();
            b[at..at + 3].copy_from_slice(&value);
            reseal(&mut b);
            assert_eq!(Keys::decode(&b).is_ok(), fits);
        }
    }

    /// A stock secret key whose first coefficient of s1 is -5, with t, pk, tr and t0 made to fit.
    fn too_long(seed: &[u8; 32]) -> Vec<u8> {
        let (_, sk) = stock(seed);
        let p = sk_decode(Set::MlDsa65, &sk);
        let mut s1 = p.s1;
        s1[0][0] = from_signed(-5);
        let mut parts = SecretParts { rho: p.rho, key: p.key, tr: p.tr, s1, s2: p.s2, t0: p.t0 };
        let (mut t, _) = public_vector(&parts.rho, &whole(&parts));
        let mut pk = vec![0; PK_LEN];
        mldsa::sign::split_public(Set::MlDsa65, &parts.rho, &mut t, &mut pk);
        parts.tr = mldsa::hash::tr(&pk);
        parts.t0 = t;
        let mut out = vec![0; Set::MlDsa65.sk_len()];
        sk_encode(Set::MlDsa65, &parts, &mut out);
        out
    }

    #[test]
    fn import_refuses_a_key_that_does_not_fit() {
        let (_, sk) = stock(&SEED);
        assert!(import(&sk, &[1; 32]).is_ok());
        assert!(matches!(import(&sk[1..], &[1; 32]), Err(Abort::Key)));
        let mut tr = sk.clone();
        tr[64] ^= 1;
        assert!(matches!(import(&tr, &[1; 32]), Err(Abort::Key)));
        let mut t0 = sk.clone();
        let last = t0.len() - 1;
        t0[last] ^= 1;
        assert!(matches!(import(&t0, &[1; 32]), Err(Abort::Key)));
        let mut rho = sk.clone();
        rho[0] ^= 1;
        assert!(matches!(import(&rho, &[1; 32]), Err(Abort::Key)));
        // A coefficient of -5 with all else consistent is refused by the range test alone.
        let long = too_long(&SEED);
        let p = sk_decode(Set::MlDsa65, &long);
        assert_eq!(p.s1[0][0], from_signed(-5));
        assert!(matches!(import(&long, &[1; 32]), Err(Abort::Key)));
    }

    /// A fault counts at the first place alone, and two like faults do not cancel.
    #[test]
    fn tests_over_many_values_keep_each_fault() {
        for count in [1, 2] {
            let mut raw = vec![0u8; SET_BYTES];
            raw[..3 * count].fill(255);
            assert_eq!((read_values(&raw, 0, 4).1, read_tags(&raw, 0).1), (1, 1));
            assert!(crate::keygen::key::read_key_tags(&raw).is_none());
            let mut low = vec![0u8; T0_AT + 2 * COMMIT_LEN];
            (0..count).for_each(|i| low[T0_AT + 2 * i + 1] = 0x20);
            let (mut t0, mut s) = (vec![0; COMMIT_LEN], vec![0; 4]);
            t0[..count].fill(-1);
            s[..count].fill(5);
            assert_eq!((read_low(&low).1, t_outside(&[0; PK_LEN], &t0), long(&s)), (1, 1, 1));
            let (mut rows, mut set) = ([[0; 256]; K], vec![[0; TAG_ROWS]; 2]);
            rows[0][..count].fill(1);
            set[0][..count].fill(1);
            assert!(differ(&rows, &[[0; 256]; K]) == 1 && !alike(&set, &[[0; TAG_ROWS]; 2]));
        }
        let changes: [fn(&mut Keys, usize); 3] = [
            |k, j| k.pair[j] = [0; 32],
            |k, j| k.pieces[j][0] = Q,
            |k, j| givers(0, j).iter().for_each(|&g| k.key_tags[j][g][0][0] = Q),
        ];
        let (_, stored) = generate(&SEED).unwrap();
        for change in changes {
            let mut keys = Keys::decode(&stored[0]).unwrap();
            change(&mut keys, 1);
            change(&mut keys, 2);
            assert_eq!(Keys::decode(&keys.encode()).err(), Some(Abort::Key));
        }
    }
}
