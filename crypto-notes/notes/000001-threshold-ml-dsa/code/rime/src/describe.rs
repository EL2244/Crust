//! Group descriptions and identity keys.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::ext;
use crate::frame::hk;
use crate::pack::Reader;
use crate::pack::join;
use crate::params::Form;
use crate::params::IDENTITY;
use crate::params::Row;
use crate::params::Suite;
use crate::wipe::Wiped;
use crate::wipe::same;

/// The seed of a party's identity key.
fn identity_seed(seed: &Key) -> Wiped<Key> {
    hk(b"identity").part(seed).secret()
}
/// The identity key of a party's seed, which a group description lists. It fails with chance under 2^-252, and the
/// party then draws another seed.
pub fn identity_key(seed: &Key) -> Result<Vec<u8>, Abort> {
    ct::wiped!(crate::wipe::STEP, {
        let vk = ext::identity(&identity_seed(seed).0);
        if vk.len() == IDENTITY { Ok(vk) } else { Err(Abort::Nobody) }
    })
}
/// A signature under the identity key, in one of the contexts round, certify, ack and attest.
pub(crate) fn identity_sign(seed: &Key, context: &[u8], msg: &[u8], rnd: &Key) -> Result<Vec<u8>, Abort> {
    match ext::sign(&identity_seed(seed).0, &join(b"rime/keygen/", context), msg, rnd) {
        Some(sig) => Ok(sig),
        None => Err(Abort::Nobody),
    }
}
pub(crate) fn identity_verify(vk: &[u8], context: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    ext::verify(vk, &join(b"rime/keygen/", context), msg, sig)
}

/// The options of a key, which bits of the suite's byte fix for its life.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Options {
    /// Bound sessions (128), in the masked form and with accept bits first.
    pub bound: bool,
    /// Wanted attempts (64), in the masked form with three signers or more.
    pub wanted: bool,
    /// Fewer attempts (32): K, above T and at most the row's, or 0 for the row's own.
    pub attempts: u16,
}

/// The group description on which the parties must agree over a channel that they trust: the suite with its options,
/// T, N, a name and the N identity keys. All calls on it but description_id test it. It is empty, and so
/// refused by them, unless name and list fit a byte and each key has its length, as no bytes part the keys.
pub fn describe_with(suite: Suite, options: Options, t: u8, name: &[u8], keys: &[Vec<u8>]) -> Vec<u8> {
    if name.len() > 255 || keys.len() > 255 || !whole(keys) {
        return Vec::new();
    }
    let fewer = options.attempts != 0;
    let byte =
        suite.byte() + 128 * u8::from(options.bound) + 64 * u8::from(options.wanted) + 32 * u8::from(fewer);
    let head = [1, byte, t, keys.len() as u8, name.len() as u8];
    let attempts = options.attempts.to_le_bytes();
    join_keys(join(&join(&head, &attempts[..2 * usize::from(fewer)]), name), keys)
}
/// The description of a key whose one option, if any, is bound sessions.
pub fn describe(suite: Suite, bound: bool, t: u8, name: &[u8], keys: &[Vec<u8>]) -> Vec<u8> {
    describe_with(suite, Options { bound, wanted: false, attempts: 0 }, t, name, keys)
}
/// Whether each key has the length of an identity key.
fn whole(keys: &[Vec<u8>]) -> bool {
    let mut ok = true;
    for j in 0..keys.len() {
        ok &= keys[j].len() == IDENTITY;
    }
    ok
}
fn join_keys(mut out: Vec<u8>, keys: &[Vec<u8>]) -> Vec<u8> {
    for j in 0..keys.len() {
        out.extend_from_slice(&keys[j]);
    }
    out
}
/// The name pid of a description, which a relying party compares with that of a group.
pub fn description_id(description: &[u8]) -> Digest {
    hk(b"description").part(description).public()
}

/// A description that decodes and lists distinct keys.
pub(crate) struct Description {
    pub bytes: Vec<u8>,
    pub row: Row,
    pub keys: Vec<Vec<u8>>,
    pub pid: Digest,
}
/// The place of a key in the list, from 1, or 0 if it is not there.
fn place_of(keys: &[Vec<u8>], vk: &[u8]) -> Party {
    let mut found = 0;
    for j in 0..keys.len() {
        if found == 0 && same(&keys[j], vk) {
            found = j as Party + 1;
        }
    }
    found
}
/// Whether a form serves the options that the high bits of the suite's byte name.
fn serves(form: Form, byte: u8, t: u8) -> bool {
    let shaped = Suite::of(byte % 32).is_some_and(Suite::shaped);
    (form == Form::Masked || form == Form::Flags || byte < 32)
        && (byte % 128 < 64 || (form == Form::Masked && t >= 3))
        && (!shaped || byte >= 128)
}
/// Whether k attempts lie above t and within the row's own, under the option of fewer attempts.
fn fits(byte: u8, t: u8, k: u16, attempts: usize) -> bool {
    byte % 64 < 32 || (k > u16::from(t) && usize::from(k) <= attempts)
}
/// The row of a suite's byte mod 32, under the options that its high bits name. k is the number of attempts that the
/// description carries under the option of fewer attempts.
fn row_of(byte: u8, t: u8, n: u8, k: u16) -> Option<Row> {
    let mut row = Row::find(Suite::of(byte % 32)?, t.into(), n.into())?;
    if !serves(row.form(), byte, t) || !fits(byte, t, k, row.attempts) {
        return None;
    }
    row.bound = byte >= 128;
    row.wanted = byte % 128 >= 64;
    if byte % 64 >= 32 {
        row.attempts = usize::from(k);
    }
    Some(row)
}
fn read_attempts(r: &mut Reader, b: &[u8], byte: u8) -> Result<u16, Abort> {
    if byte % 64 >= 32 { r.word(b) } else { Ok(0) }
}
/// Reads the head and the name of a description, and gives its row.
fn read_row(r: &mut Reader, b: &[u8]) -> Result<Row, Abort> {
    let head: [u8; 5] = r.array(b)?;
    let k = read_attempts(r, b, head[1])?;
    r.skip(b, usize::from(head[4]))?;
    if head[0] != 1 {
        return Err(Abort::Malformed);
    }
    match row_of(head[1], head[2], head[3], k) {
        Some(row) => Ok(row),
        None => Err(Abort::Malformed),
    }
}
/// Reads one more key, and says whether it is there and new.
fn read_key(r: &mut Reader, b: &[u8], keys: &mut Vec<Vec<u8>>) -> bool {
    match r.take(b, IDENTITY) {
        Ok(vk) => {
            let new = place_of(keys, &vk) == 0;
            keys.push(vk);
            new
        }
        Err(_) => false,
    }
}
fn read_keys(r: &mut Reader, b: &[u8], n: u16) -> Result<Vec<Vec<u8>>, Abort> {
    let (mut keys, mut ok) = (Vec::new(), true);
    for _ in 0..n {
        if ok {
            ok = read_key(r, b, &mut keys);
        }
    }
    if ok { Ok(keys) } else { Err(Abort::Malformed) }
}
impl Description {
    /// Reads a description (V1).
    pub(crate) fn read(b: &[u8]) -> Result<Self, Abort> {
        let mut r = Reader::new(Abort::Malformed);
        let row = read_row(&mut r, b)?;
        let keys = read_keys(&mut r, b, row.n)?;
        r.done(b)?;
        Ok(Self { bytes: b.to_vec(), row, keys, pid: description_id(b) })
    }
    /// The party whose identity key a seed gives.
    pub(crate) fn party_of(&self, seed: &Key) -> Result<Party, Abort> {
        let i = place_of(&self.keys, &Wiped::new(identity_key(seed)?).0);
        if i == 0 { Err(Abort::Nobody) } else { Ok(i) }
    }
    /// The identity key of party j.
    pub(crate) fn key(&self, j: Party) -> &[u8] {
        &self.keys[usize::from(j) - 1]
    }
}
