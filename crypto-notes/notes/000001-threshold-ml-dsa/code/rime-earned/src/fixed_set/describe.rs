//! Group descriptions and identity keys.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::ext;
use crate::ext::IDENTITY;
use crate::frame::hk;
use crate::pack::join;
use crate::params::Kind;
use crate::params::Row;
use crate::wipe::Wiped;
use crate::wipe::same;
use mldsa::Set;

/// Bytes of the head with the digest of the row.
const HEAD: usize = 6 + 64;

/// The byte that names this form among Rime's suites, in the format of the row.
fn suite(row: &Row) -> u8 {
    if row.set == Set::MlDsa65 { 21 } else { 22 }
}

/// The seed of a party's identity key.
fn identity_seed(seed: &Key) -> Wiped<Key> {
    hk(b"identity").part(seed).secret()
}
/// The identity key of a party's seed, which a group description lists. It fails with chance under 2^-252, and the
/// party then draws another seed. A seed of zeros, as an erased one, gives none.
pub fn identity_key(seed: &Key) -> Result<Vec<u8>, Abort> {
    ct::wiped!(crate::wipe::STEP, {
        if same(seed, &[0; 32]) {
            return Err(Abort::Refused);
        }
        let vk = ext::identity(&identity_seed(seed).0);
        if vk.len() == IDENTITY { Ok(vk) } else { Err(Abort::Nobody) }
    })
}
/// A signature under the identity key, in one of the contexts round and certify.
pub(crate) fn identity_sign(seed: &Key, context: &[u8], msg: &[u8], rnd: &Key) -> Result<Vec<u8>, Abort> {
    match ext::sign(&identity_seed(seed).0, &join(b"rime/keygen/", context), msg, rnd) {
        Some(sig) => Ok(sig),
        None => Err(Abort::Nobody),
    }
}
pub(crate) fn identity_verify(vk: &[u8], context: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    ext::verify(vk, &join(b"rime/keygen/", context), msg, sig)
}

/// Whether each key has the length of an identity key.
fn whole(keys: &[Vec<u8>]) -> bool {
    let mut ok = true;
    for j in 0..keys.len() {
        ok &= keys[j].len() == IDENTITY;
    }
    ok
}
/// The group description on which the parties must agree over a channel that they trust: the row, a name and
/// the T identity keys. All calls on it but description_id test it. It is empty, and so refused by them,
/// unless name and list fit a byte and each key has its length, since the bytes do not part the keys.
pub fn describe(row: &Row, name: &[u8], keys: &[Vec<u8>]) -> Vec<u8> {
    if name.len() > 255 || keys.len() > 255 || !whole(keys) {
        return Vec::new();
    }
    let head = [1, suite(row), row.t as u8, keys.len() as u8, name.len() as u8, row.number];
    let mut out = join(&join(&head, &row.digest()), name);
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
/// The row that the head names, if it is one for a fixed set, and version, suite, T, N and the digest fit it.
fn read_row(b: &[u8]) -> Result<Row, Abort> {
    match Row::find(b[5]) {
        Some(row) => {
            let sizes = usize::from(b[2]) == row.t && b[3] == b[2];
            if row.kind != Kind::Fixed || b[0] != 1 || b[1] != suite(&row) || !sizes {
                Err(Abort::Malformed)
            } else if !same(&b[6..HEAD], &row.digest()) {
                Err(Abort::Refused)
            } else {
                Ok(row)
            }
        }
        None => Err(Abort::Malformed),
    }
}
/// The t keys from place at on, and whether they are distinct.
fn read_keys(b: &[u8], at: usize, t: usize) -> (Vec<Vec<u8>>, bool) {
    let (mut keys, mut distinct) = (Vec::new(), true);
    for j in 0..t {
        let vk = b[at + IDENTITY * j..at + IDENTITY * (j + 1)].to_vec();
        distinct &= place_of(&keys, &vk) == 0;
        keys.push(vk);
    }
    (keys, distinct)
}
impl Description {
    /// Reads a description: (V1) but for the own key.
    pub(crate) fn read(b: &[u8]) -> Result<Self, Abort> {
        if b.len() < HEAD {
            return Err(Abort::Malformed);
        }
        let row = read_row(b)?;
        let at = HEAD + usize::from(b[4]);
        if b.len() != at + IDENTITY * row.t {
            return Err(Abort::Malformed);
        }
        let (keys, distinct) = read_keys(b, at, row.t);
        if !distinct {
            return Err(Abort::Malformed);
        }
        Ok(Self { bytes: b.to_vec(), row, keys, pid: description_id(b) })
    }
    /// The number T of parties.
    pub(crate) fn t(&self) -> Party {
        self.row.t as Party
    }
    /// The party whose identity key a seed gives. A seed with no place is a fault. A fault can strike the key that it
    /// forms, so it wipes the key.
    pub(crate) fn party_of(&self, seed: &Key) -> Result<Party, Abort> {
        let Ok(own) = identity_key(seed) else { return Err(Abort::Fault) };
        let i = place_of(&self.keys, &Wiped::new(own).0);
        if i == 0 { Err(Abort::Fault) } else { Ok(i) }
    }
    /// The identity key of party j.
    pub(crate) fn key(&self, j: Party) -> &[u8] {
        &self.keys[usize::from(j) - 1]
    }
}
