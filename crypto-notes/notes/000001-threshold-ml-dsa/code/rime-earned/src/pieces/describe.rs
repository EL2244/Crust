//! Enrolments and group descriptions.
use crate::Abort;
use crate::Digest;
use crate::Party;
use crate::ext;
use crate::ext::IDENTITY;
use crate::ext::KEM;
use crate::pack::join;
use crate::params::Kind;
use crate::params::Row;
use crate::pieces::labels;
use crate::pieces::ramp;
use crate::wipe::Wiped;
use crate::wipe::same;

/// The byte that names this form. The forms of specs/rime-wider.md and specs/rime-capped-any.md, whose enrolments and
/// labels serve here too, take 1 to 4.
const FORM: u8 = 5;
/// Bytes of the name with the digest of the row, and of an enrolment.
pub(crate) const HEAD: usize = 4 + 64;
const ENROLMENT: usize = IDENTITY + KEM;
/// The context of identity signatures.
pub(crate) const CONTEXT: &[u8] = b"rime-wider/keygen";

/// The identity key and the encapsulation key of a party's seed, which a description lists. It fails with chance
/// under 2^-252, and the party then draws another seed. A seed of zeros, as an erased one, gives none.
pub fn enrol(seed: &[u8; 64]) -> Result<Vec<u8>, Abort> {
    ct::wiped!(crate::wipe::STEP, {
        if same(seed, &[0; 64]) {
            return Err(Abort::Refused);
        }
        let vk = Wiped::new(ext::identity(&ramp::sub_seed(seed, b"identity").0));
        let ek = Wiped::new(ext::kem_public(&ramp::sub_seed64(seed, b"kem").0));
        if vk.0.len() + ek.0.len() == ENROLMENT { Ok(join(&vk.0, &ek.0)) } else { Err(Abort::Nobody) }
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
/// The group description on which the parties must agree over a channel that they trust: the row and the N
/// enrolments. The calls that take a description test it. It is empty, and so refused by each of them, unless each
/// enrolment has its length, since the bytes do not part the enrolments.
pub fn describe(row: &Row, enrolments: &[Vec<u8>]) -> Vec<u8> {
    if !whole(enrolments) {
        return Vec::new();
    }
    let mut out = join(&[FORM, row.t as u8, row.n as u8, row.number], &row.digest());
    for j in 0..enrolments.len() {
        out.extend_from_slice(&enrolments[j]);
    }
    out
}

/// A description that passed (V1), but for the own enrolment.
pub(crate) struct Description {
    pub bytes: Vec<u8>,
    pub row: Row,
    pub did: Digest,
}
/// The row that the name gives, if form, kind, T, N and the digest fit it.
fn read_row(b: &[u8]) -> Result<Row, Abort> {
    match Row::find(b[3]) {
        Some(row) => {
            if b[0] != FORM || row.kind != Kind::Pieces || b[1..3] != [row.t as u8, row.n as u8] {
                Err(Abort::Malformed)
            } else if !same(&b[4..HEAD], &row.digest()) {
                Err(Abort::Refused)
            } else {
                Ok(row)
            }
        }
        None => Err(Abort::Malformed),
    }
}
impl Description {
    /// Reads a description.
    pub(crate) fn read(b: &[u8]) -> Result<Self, Abort> {
        if b.len() < HEAD {
            return Err(Abort::Malformed);
        }
        let row = read_row(b)?;
        if b.len() != HEAD + ENROLMENT * row.n {
            return Err(Abort::Malformed);
        }
        let d = Self { bytes: b.to_vec(), row, did: labels::description(b) };
        let invalid = d.invalid();
        if invalid != 0 {
            return Err(Abort::Party(invalid));
        }
        if d.distinct() { Ok(d) } else { Err(Abort::Nobody) }
    }
    /// The number N of parties.
    pub(crate) fn n(&self) -> Party {
        self.row.n as Party
    }
    fn enrolment(&self, j: Party) -> &[u8] {
        let at = HEAD + ENROLMENT * (usize::from(j) - 1);
        &self.bytes[at..at + ENROLMENT]
    }
    /// The identity key and the encapsulation key of party j.
    pub(crate) fn identity(&self, j: Party) -> &[u8] {
        &self.enrolment(j)[..IDENTITY]
    }
    pub(crate) fn kem(&self, j: Party) -> &[u8] {
        &self.enrolment(j)[IDENTITY..]
    }
    /// The least party whose encapsulation key fails its check, or 0.
    fn invalid(&self) -> Party {
        let mut failed = 0;
        for j in 1..self.n() + 1 {
            if failed == 0 && !ext::kem_valid(self.kem(j)) {
                failed = j;
            }
        }
        failed
    }
    /// Whether no party below j has one of its keys.
    fn fresh_keys(&self, j: Party) -> bool {
        let mut fine = true;
        for l in 1..j {
            fine &= !same(self.identity(j), self.identity(l)) && !same(self.kem(j), self.kem(l));
        }
        fine
    }
    fn distinct(&self) -> bool {
        let mut fine = true;
        for j in 1..self.n() + 1 {
            fine &= self.fresh_keys(j);
        }
        fine
    }
    /// The place of a whole enrolment, or 0.
    fn place_of(&self, own: &[u8]) -> Party {
        let mut found = 0;
        for j in 1..self.n() + 1 {
            if same(self.enrolment(j), own) {
                found = j;
            }
        }
        found
    }
    /// The party whose enrolment a seed gives. A seed with no place is a fault. A fault can strike the keys that it forms,
    /// so it wipes them.
    pub(crate) fn party_of(&self, seed: &[u8; 64]) -> Result<Party, Abort> {
        let Ok(own) = enrol(seed) else { return Err(Abort::Fault) };
        let i = self.place_of(&Wiped::new(own).0);
        if i == 0 { Err(Abort::Fault) } else { Ok(i) }
    }
    /// Whether sig is the signature of party j on its entry of round r.
    pub(crate) fn signed(&self, over: &Digest, r: u8, j: Party, body: &[u8], sig: &[u8]) -> bool {
        ext::verify(self.identity(j), CONTEXT, &labels::entry(&self.did, over, r, j, body), sig)
    }
}
