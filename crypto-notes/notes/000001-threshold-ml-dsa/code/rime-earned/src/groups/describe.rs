//! Enrolments and descriptions.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::ext;
use crate::ext::IDENTITY;
use crate::ext::KEM;
use crate::groups::class::Class;
use crate::groups::draw::hk;
use crate::pack::join;
use crate::params::Row;
use crate::wipe::STEP;
use crate::wipe::Wiped;
use crate::wipe::same;
use mldsa::Xof;

/// The first byte of a description. Glaze's descriptions, whose enrolments and labels serve here too, take 1 to 4.
const VERSION: u8 = 5;
/// The bytes that name the two uses.
const RUNS: u8 = 1;
const DEAL: u8 = 2;
/// Bytes before the keys, and of the keys of a party.
const HEAD: usize = 5 + 8 + 64;
const ENROLMENT: usize = IDENTITY + KEM;

/// The one use of a description, which the application approves with it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Use {
    /// Runs of the five rounds.
    Runs,
    /// One deal, by the dealer with this identity key.
    Deal(Vec<u8>),
}

pub(crate) fn identity_seed(seed: &[u8; 64]) -> Wiped<Key> {
    let mut out = Wiped::new([0; 32]);
    Xof::labelled(b"glaze/enrol-identity").with(seed).finish().squeeze(&mut out.0[..]);
    out
}
pub(crate) fn kem_seed(seed: &[u8; 64]) -> Wiped<Digest> {
    let mut out = Wiped::new([0; 64]);
    Xof::labelled(b"glaze/enrol-kem").with(seed).finish().squeeze(&mut out.0[..]);
    out
}
/// The identity key of a lasting seed, which a description names for its dealer. A seed of zeros, as an erased one,
/// gives none.
pub fn dealer_key(seed: &[u8; 64]) -> Result<Vec<u8>, Abort> {
    ct::wiped!(STEP, {
        if same(seed, &[0; 64]) {
            return Err(Abort::Refused);
        }
        let vk = ext::identity(&identity_seed(seed).0);
        if vk.len() == IDENTITY { Ok(vk) } else { Err(Abort::Nobody) }
    })
}
/// The identity key and the encapsulation key of a party's lasting seed, which a description lists.
pub fn enrol(seed: &[u8; 64]) -> Result<Vec<u8>, Abort> {
    ct::wiped!(STEP, {
        let vk = Wiped::new(dealer_key(seed)?);
        Ok(join(&vk.0, &Wiped::new(ext::kem_public(&kem_seed(seed).0)).0))
    })
}

/// Whether each entry has the length of an enrolment.
fn whole(keys: &[Vec<u8>]) -> bool {
    let mut ok = true;
    for j in 0..keys.len() {
        ok &= keys[j].len() == ENROLMENT;
    }
    ok
}
/// The byte of a use, and the key that follows the head.
fn use_bytes(purpose: &Use) -> (u8, Vec<u8>) {
    match purpose {
        Use::Runs => (RUNS, Vec::new()),
        Use::Deal(vk) => (DEAL, vk.clone()),
    }
}
/// The description on which the parties must agree over a channel that they trust: the row, the use, a serial that
/// tells the keys of one committee apart, and the N enrolments. All calls on it but description_id test it.
/// It is empty, and so refused by them, unless the row lies on small groups and each key has its length.
pub fn describe(row: &Row, purpose: &Use, serial: u64, enrolments: &[Vec<u8>]) -> Vec<u8> {
    let (byte, dealer) = use_bytes(purpose);
    let class = match Class::of(row) {
        Some(class) => class,
        None => return Vec::new(),
    };
    if !whole(enrolments) || dealer.len() != IDENTITY * usize::from(byte == DEAL) {
        return Vec::new();
    }
    let mut out = join(&[VERSION, byte, row.number, row.t as u8, row.n as u8], &serial.to_le_bytes());
    out.extend_from_slice(&class.digest());
    out.extend_from_slice(&dealer);
    for j in 0..enrolments.len() {
        out.extend_from_slice(&enrolments[j]);
    }
    out
}
/// The name did of a description, which a relying party compares with that of a group.
pub fn description_id(description: &[u8]) -> Digest {
    hk(b"description").with(description).digest64()
}

/// A description that passed (G0).
pub(crate) struct Description {
    pub bytes: Vec<u8>,
    pub class: Class,
    pub did: Digest,
    /// Whether it serves a deal, and else runs.
    pub dealt: bool,
}
/// The class of the row that the head names, if version, use, T, N and cd fit it.
fn read_class(b: &[u8]) -> Result<Class, Abort> {
    let class = match Row::find(b[2]) {
        Some(row) => Class::of(&row),
        None => None,
    };
    match class {
        Some(class) => {
            let sizes = usize::from(b[3]) == class.t() && usize::from(b[4]) == class.n();
            if b[0] != VERSION || (b[1] != RUNS && b[1] != DEAL) || !sizes {
                Err(Abort::Malformed)
            } else if !same(&b[13..HEAD], &class.digest()) {
                Err(Abort::Refused)
            } else {
                Ok(class)
            }
        }
        None => Err(Abort::Malformed),
    }
}
impl Description {
    /// (G0).
    pub(crate) fn read(b: &[u8]) -> Result<Self, Abort> {
        if b.len() < HEAD {
            return Err(Abort::Malformed);
        }
        let class = read_class(b)?;
        let d = Self { bytes: b.to_vec(), class, did: description_id(b), dealt: b[1] == DEAL };
        if b.len() != d.keys_at() + ENROLMENT * d.class.n() {
            return Err(Abort::Malformed);
        }
        let invalid = d.invalid();
        if invalid < d.class.n() {
            return Err(Abort::Party(invalid as Party));
        }
        if d.distinct() { Ok(d) } else { Err(Abort::Nobody) }
    }
    fn keys_at(&self) -> usize {
        HEAD + IDENTITY * usize::from(self.dealt)
    }
    /// The identity key of the dealer, which is empty in a description for runs.
    pub(crate) fn dealer(&self) -> &[u8] {
        &self.bytes[HEAD..self.keys_at()]
    }
    /// Both keys of party j, its identity key and its encapsulation key.
    pub(crate) fn both(&self, j: usize) -> &[u8] {
        let at = self.keys_at() + ENROLMENT * j;
        &self.bytes[at..at + ENROLMENT]
    }
    pub(crate) fn identity(&self, j: usize) -> &[u8] {
        &self.both(j)[..IDENTITY]
    }
    pub(crate) fn kem(&self, j: usize) -> &[u8] {
        &self.both(j)[IDENTITY..]
    }
    /// The least party whose encapsulation key fails its check, or N.
    fn invalid(&self) -> usize {
        let mut failed = self.class.n();
        for j in 0..self.class.n() {
            if failed == self.class.n() && !ext::kem_valid(self.kem(j)) {
                failed = j;
            }
        }
        failed
    }
    /// Whether neither the dealer nor a party below j has one of its keys.
    fn fresh_keys(&self, j: usize) -> bool {
        let mut fine = !same(self.identity(j), self.dealer());
        for l in 0..j {
            fine &= !same(self.identity(j), self.identity(l)) && !same(self.kem(j), self.kem(l));
        }
        fine
    }
    fn distinct(&self) -> bool {
        let mut fine = true;
        for j in 0..self.class.n() {
            fine &= self.fresh_keys(j);
        }
        fine
    }
    /// The place of a whole enrolment, or N.
    fn place_of(&self, own: &[u8]) -> usize {
        let mut found = self.class.n();
        for j in 0..self.class.n() {
            if same(self.both(j), own) {
                found = j;
            }
        }
        found
    }
    /// The party at whose place both keys of a seed stand. A seed with no place is a fault. A fault can strike the keys
    /// that it forms, so it wipes them.
    pub(crate) fn party_of(&self, seed: &[u8; 64]) -> Result<usize, Abort> {
        let Ok(own) = enrol(seed) else { return Err(Abort::Fault) };
        let i = self.place_of(&Wiped::new(own).0);
        if i < self.class.n() { Ok(i) } else { Err(Abort::Fault) }
    }
}
