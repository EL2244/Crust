//! Group descriptions and identity keys.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::ext;
use crate::ext::IDENTITY;
use crate::frame::hk;
use crate::pack::join;
use crate::params::Form;
use crate::params::Row;
use crate::sets;
use crate::wipe::Wiped;
use crate::wipe::same;

/// The version of a description, which Rime's crates refuse, and the bytes of its head.
const VERSION: u8 = 3;
const HEAD: usize = 8;

/// The seed of a party's identity key.
fn identity_seed(seed: &Key) -> Wiped<Key> {
    hk(b"identity").part(seed).secret()
}
/// The identity key of a party's seed, which a group description lists. It fails with chance under 2^-252, and the
/// party then draws another seed. A seed of zeros is refused, here and in each call that takes a seed.
pub fn identity_key(seed: &Key) -> Result<Vec<u8>, Abort> {
    ct::wiped!(crate::wipe::STEP, {
        if same(seed, &[0; 32]) {
            return Err(Abort::Refused);
        }
        let vk = ext::identity(&identity_seed(seed).0);
        #[cfg(test)]
        let vk = crate::switch::unless(crate::switch::Rare::Identity, vk);
        if vk.len() == IDENTITY { Ok(vk) } else { Err(Abort::Nobody) }
    })
}
/// A signature under the identity key, in one of the contexts round and certify.
pub(crate) fn identity_sign(seed: &Key, context: &[u8], msg: &[u8], rnd: &Key) -> Result<Vec<u8>, Abort> {
    let sig = ext::sign(&identity_seed(seed).0, &join(b"rime/keygen/", context), msg, rnd);
    #[cfg(test)]
    let sig = crate::switch::unless(crate::switch::Rare::Signature, sig);
    match sig {
        Some(sig) => Ok(sig),
        None => Err(Abort::Nobody),
    }
}
pub(crate) fn identity_verify(vk: &[u8], context: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    ext::verify(vk, &join(b"rime/keygen/", context), msg, sig)
}

fn form_byte(form: Form) -> u8 {
    match form {
        Form::Three => 0,
        Form::Pairs => 1,
        Form::Slots => 2,
    }
}
/// Whether each key has the length of an identity key.
fn whole(keys: &[Vec<u8>]) -> bool {
    let mut ok = true;
    for j in 0..keys.len() {
        ok &= keys[j].len() == IDENTITY;
    }
    ok
}
/// The group description on which the parties must agree over a channel that they trust: the form, the row, the number
/// t of approvers, the team of party 1 (0 for three signers), a name and the identity keys. The calls that
/// take a description test it, but description_id only hashes it. It is empty, and so refused by the others,
/// unless name and list fit a byte and each key has its length, since the bytes do not part the keys.
pub fn describe(form: Form, row: &Row, t: u8, team: Parties, name: &[u8], keys: &[Vec<u8>]) -> Vec<u8> {
    if name.len() > 255 || keys.len() > 255 || !whole(keys) {
        return Vec::new();
    }
    let head = [VERSION, form_byte(form), row.number, t, keys.len() as u8, name.len() as u8];
    let mut out = join(&join(&head, &team.to_le_bytes()), name);
    for j in 0..keys.len() {
        out.extend_from_slice(&keys[j]);
    }
    out
}
/// The name of a description, which a relying party compares with that of a group.
pub fn description_id(description: &[u8]) -> Digest {
    hk(b"description").part(description).public()
}

/// What the head of a description fixes.
#[derive(Clone)]
pub(crate) struct Terms {
    pub form: Form,
    pub row: Row,
    pub t: u16,
    pub n: u16,
    /// The team of party 1, or 0 for three signers.
    pub team: Parties,
    /// The blocks in increasing order. Each indexes a piece, which the parties outside it hold.
    pub blocks: Vec<Parties>,
}
impl Terms {
    /// Whether the keys of F come from the seeds of the pieces.
    pub(crate) fn seeded(&self) -> bool {
        self.form == Form::Three
    }
    /// The parties that take part in a pool.
    pub(crate) fn places(&self) -> usize {
        if self.form == Form::Three { 3 } else { 4 }
    }
    /// Whether s is a set that can take part: three parties, or two of each team.
    pub(crate) fn serves(&self, s: Parties) -> bool {
        let inside = s & !sets::all(self.n) == 0 && sets::size(s) == self.places();
        inside && (self.form == Form::Three || sets::size(s & self.team) == 2)
    }
}
fn singles(n: u16) -> Vec<Parties> {
    let mut out = Vec::new();
    for i in 1..n + 1 {
        out.push(sets::only(i));
    }
    out
}
/// The terms of three signers, or of two teams with two parties or more in each.
fn terms(form: Form, row: Row, t: u16, n: u16, team: Parties) -> Result<Terms, Abort> {
    if form == Form::Three {
        if !row.three() || n != row.n || t < 2 || t > 3 || team != 0 {
            return Err(Abort::Malformed);
        }
        return Ok(Terms { form, row, t, n, team, blocks: singles(n) });
    }
    if row.three() || n < 4 || n > 16 || t < 2 || t > 4 {
        return Err(Abort::Malformed);
    }
    let other = sets::all(n) & !team;
    if team & !sets::all(n) != 0 || !sets::has(team, 1) || sets::size(team) < 2 || sets::size(other) < 2 {
        return Err(Abort::Malformed);
    }
    Ok(Terms { form, row, t, n, team, blocks: vec![team.min(other), team.max(other)] })
}
fn read_terms(b: &[u8]) -> Result<Terms, Abort> {
    let form = match b[1] {
        0 => Form::Three,
        1 => Form::Pairs,
        2 => Form::Slots,
        _ => return Err(Abort::Malformed),
    };
    match Row::find(b[2]) {
        Some(row) => terms(form, row, u16::from(b[3]), u16::from(b[4]), u16::from_le_bytes([b[6], b[7]])),
        None => Err(Abort::Malformed),
    }
}

/// A description that decodes and lists distinct keys.
pub(crate) struct Description {
    pub bytes: Vec<u8>,
    pub terms: Terms,
    pub keys: Vec<Vec<u8>>,
    /// The hash of the description, which Rime's specification calls pid.
    pub did: Digest,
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
/// The n keys from place at on, and whether they are distinct.
fn read_keys(b: &[u8], at: usize, n: usize) -> (Vec<Vec<u8>>, bool) {
    let (mut keys, mut distinct) = (Vec::new(), true);
    for j in 0..n {
        let vk = b[at + IDENTITY * j..at + IDENTITY * (j + 1)].to_vec();
        distinct &= place_of(&keys, &vk) == 0;
        keys.push(vk);
    }
    (keys, distinct)
}
impl Description {
    /// Reads a description: (V1) but for the own key.
    pub(crate) fn read(b: &[u8]) -> Result<Self, Abort> {
        if b.len() < HEAD || b[0] != VERSION {
            return Err(Abort::Malformed);
        }
        let terms = read_terms(b)?;
        let (at, n) = (HEAD + usize::from(b[5]), usize::from(terms.n));
        if b.len() != at + IDENTITY * n {
            return Err(Abort::Malformed);
        }
        let (keys, distinct) = read_keys(b, at, n);
        if !distinct {
            return Err(Abort::Malformed);
        }
        Ok(Self { bytes: b.to_vec(), terms, keys, did: description_id(b) })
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
