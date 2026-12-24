//! The committee, the stored share of section 1 of specs/moulin-majority.md and the report of a key, with their byte
//! encodings.
use std::sync::Arc;

use crate::field::{Fp, Fq, Scalar};
use crate::fips::{LEN_K, LEN_L, Matrix, PublicKey};
use crate::hash::{Digest, Span, digest, encode, hash, spans, spans_as};
use crate::link::{PAIR_KEY, PairKeys, same};
use crate::secret::Secret;
use crate::task::VERSION;
use crate::wire::{Vector, fits, read_into, read_values, write_values};

/// The length in bytes of a party's ML-KEM-1024 encapsulation key (its host key), as the committee holds it.
pub const HOST_KEY: usize = 1_568;
/// The length in bytes of a committee's title, which ends its encoding after the 32-byte label.
pub const TITLE: usize = 64;
const AFTER: usize = 32 + TITLE;
/// The number of values in a party's share modulo P of a stored share: the 2,816 values of s and then the 128
/// coefficients of Γ. Its share of s1 modulo q has `SHARE_Q` values.
pub const SHARE: usize = 2_944;
pub const SHARE_Q: usize = LEN_L;
/// The ids of the parameter sets that a committee may name: 32 alone, the id of the one set in params.rs.
pub const PARAM_SETS: [usize; 1] = [32];
/// A committee's third byte is the id of its parameter set plus this number. The sum 97 names this encoding,
/// so that bytes with a bare id in that place do not read as a committee.
pub const MARK: u8 = 65;

/// The encoding of a committee: t, n and the marked parameter set, the n host keys in order of party index, a
/// 32-byte label and the title. It is the description of the specification, and the label starts with its
/// order number.
#[derive(Clone, Debug)]
pub struct Committee(Vec<u8>);

/// The host key of this party in the bytes of a committee.
fn key_at(bytes: &[u8], party: u8) -> &[u8] {
    &bytes[3 + HOST_KEY * (party as usize - 1)..3 + HOST_KEY * party as usize]
}

/// The least of the first n parties whose host key is this one.
fn party_of(bytes: &[u8], n: u8, key: &[u8]) -> Option<u8> {
    for below in 0..n {
        if key_at(bytes, below + 1) == key {
            return Some(below + 1);
        }
    }
    None
}

/// Whether no party among the first n repeats the host key of a party of lower index.
fn distinct(bytes: &[u8], n: u8) -> bool {
    for below in 0..n {
        if party_of(bytes, below, key_at(bytes, below + 1)).is_some() {
            return false;
        }
    }
    true
}

/// Whether the third byte of a committee is the mark 97, the parameter set 32 plus `MARK`.
fn marks(byte: u8) -> bool {
    byte == MARK + PARAM_SETS[0] as u8
}

/// The order number of a committee: the first 8 bytes of its label, low byte first.
fn order(label: &[u8; 32]) -> u64 {
    u64::from_le_bytes([label[0], label[1], label[2], label[3], label[4], label[5], label[6], label[7]])
}

impl Committee {
    /// The committee of these bytes, if 3 <= t <= n <= 128, its third byte is the mark 97, it holds n
    /// distinct host keys, and a 32-byte label and a 64-byte title end it.
    pub fn read(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 3 {
            return None;
        }
        let (t, n, params) = (bytes[0], bytes[1], bytes[2]);
        let formed = bytes.len() == 3 + HOST_KEY * n as usize + AFTER;
        if 3 <= t && t <= n && n <= 128 && marks(params) && formed && distinct(bytes, n) {
            Some(Self(bytes.to_vec()))
        } else {
            None
        }
    }

    /// The bytes after the host keys: the label and then the title.
    fn more(&self) -> &[u8] {
        &self.0[3 + HOST_KEY * self.n()..]
    }

    pub fn label(&self) -> &[u8; 32] {
        self.more()[..32].try_into().expect("the label follows the host keys")
    }

    /// The title, which approvals, trust and the tests of a resharing read.
    pub fn title(&self) -> &[u8; TITLE] {
        self.more()[32..].try_into().expect("the title follows the label")
    }

    /// Whether a key may move from this committee to the new one: both have one title, and the new one has
    /// the higher order number (section 11 of specs/moulin-majority.md).
    pub fn precedes(&self, new: &Committee) -> bool {
        order(self.label()) < order(new.label()) && self.title() == new.title()
    }

    /// Whether the two committees list no host key in common.
    pub fn apart(&self, new: &Committee) -> bool {
        for below in 0..new.0[1] {
            if party_of(&self.0, self.0[1], key_at(&new.0, below + 1)).is_some() {
                return false;
            }
        }
        true
    }

    /// Whether each of these indices is a party of the committee, that is, lies in 1 to n.
    pub fn holds(&self, parties: &[u8]) -> bool {
        let n = self.0[1];
        for i in 0..parties.len() {
            if parties[i] < 1 || parties[i] > n {
                return false;
            }
        }
        true
    }

    pub fn bytes(&self) -> &[u8] {
        &self.0
    }

    pub fn hash(&self) -> Digest {
        hash("cohort", &[&self.0])
    }

    pub fn t(&self) -> usize {
        self.0[0] as usize
    }

    /// f, the largest number of corrupt parties that the committee tolerates.
    pub fn f(&self) -> usize {
        (self.t() - 1) / 2
    }

    pub fn n(&self) -> usize {
        self.0[1] as usize
    }

    /// The parameter set, 32, whose constants the circuit takes.
    pub fn params(&self) -> usize {
        (self.0[2] - MARK) as usize
    }

    pub fn key(&self, party: u8) -> &[u8] {
        key_at(&self.0, party)
    }

    /// The index of the party with this host key, if any.
    pub fn party(&self, key: &[u8]) -> Option<u8> {
        party_of(&self.0, self.0[1], key)
    }
}

/// The stored share: what a party keeps on disk for one key.
pub struct KeyShare {
    pub name: Digest,
    pub committee: Committee,
    pub party: u8,
    pub key: PublicKey,
    /// The name of the old stored share if a resharing wrote this one, and else empty. The report ends with
    /// it.
    pub origin: Vec<u8>,
    /// The party's shares modulo P of the key s and of coefficients 0 to 127 of Γ, on polynomials of degree f
    /// over all parties.
    pub share: Secret<Vec<Fp>>,
    /// The party's shares modulo q of s1.
    pub share_q: Secret<Vec<Fq>>,
    pub keys: PairKeys,
}

/// The encoding of t, coefficient by coefficient.
fn write_t(key: &PublicKey) -> Vec<u8> {
    write_values(key.t())
}

/// The public key with the matrix expanded from rho and the vector t, if each encoded part has its form.
fn read_key(rho: &[u8], t: &[u8]) -> Option<PublicKey> {
    let rho: [u8; 32] = rho.try_into().ok()?;
    if !fits(&[Vector::of::<Fq>(LEN_K)], t) {
        return None;
    }
    Some(PublicKey::new(Matrix::expand(&rho), read_values::<Fq>(t)))
}

/// The image of a key: the hash of A times the first 1,280 values of t.
fn image(key: &PublicKey) -> Digest {
    hash("image", &[&write_values(&key.matrix().times(&key.t()[..LEN_L]))])
}

/// The hash of a key, which the task of a batch or a resharing names. At an old party the image is that of
/// its stored share, which `KeyShare::read` has tested.
pub fn key_hash(key: &PublicKey) -> Digest {
    hash("key", &[key.matrix().rho(), &write_t(key), &image(key)])
}

/// The first byte of the message that a certificate signs. Formatted messages of FIPS 204 start with 0 or 1,
/// so they never equal it.
pub const HOLDS: u8 = 255;

/// The formatted message M' of a certificate, by which a key signs the whole report of the run that wrote its
/// stored share.
pub fn holding(report: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(65);
    out.push(HOLDS);
    out.extend_from_slice(&hash("holds", &[report]));
    out
}

/// The offset of the party's own unused place among its pairwise keys.
fn own(party: u8) -> usize {
    PAIR_KEY * (party as usize - 1)
}

/// The lengths of the parts of a stored share on n parties, with an origin of this length.
fn lengths(n: usize, origin: usize) -> [usize; 12] {
    let committee = 3 + HOST_KEY * n + AFTER;
    let t = Vector::of::<Fq>(LEN_K).len();
    let (share, share_q) = (Vector::of::<Fp>(SHARE).len(), Vector::of::<Fq>(SHARE_Q).len());
    [VERSION.len(), 64, committee, 1, 32, t, 64, origin, share, share_q, PAIR_KEY * (n - 1), 64]
}

/// The parts of a stored share on any number of parties, with an empty origin or a name as origin.
fn parts_of(bytes: &[u8]) -> Option<Vec<Span>> {
    for n in 2..129 {
        let first = spans_as(bytes, &lengths(n, 0));
        if first.is_some() {
            return first;
        }
        let reshared = spans_as(bytes, &lengths(n, 64));
        if reshared.is_some() {
            return reshared;
        }
    }
    None
}

/// The pairwise keys without the party's own place.
fn others(keys: &[u8], party: u8) -> Secret<Vec<u8>> {
    let mut out = Secret::new(Vec::with_capacity(keys.len() - PAIR_KEY));
    out.extend_from_slice(&keys[..own(party)]);
    out.extend_from_slice(&keys[own(party) + PAIR_KEY..]);
    out
}

/// The pairwise keys with zeros at the party's own place.
fn with_own(others: &[u8], party: u8) -> Secret<Vec<u8>> {
    let mut out = Secret::new(Vec::with_capacity(others.len() + PAIR_KEY));
    out.extend_from_slice(&others[..own(party)]);
    out.extend_from_slice(&[0; PAIR_KEY]);
    out.extend_from_slice(&others[own(party)..]);
    out
}

/// The hash that ends a stored share under a name. A torn stored share fails `KeyShare::read` on it, and so
/// does one stored under another name.
fn closing(name: &Digest, body: &[u8]) -> Digest {
    hash("record", &[name, body])
}

/// The values of a stored part. `KeyShare::read` checks them against the stored hash.
fn read_back<F: Scalar>(stored: &[u8]) -> Secret<Vec<F>> {
    let mut values = Secret::new(Vec::new());
    read_into(stored, &mut values);
    values
}

impl KeyShare {
    /// The bytes of the stored share, which end with its hash under its name.
    pub fn write(&self) -> Secret<Vec<u8>> {
        let (t, share, share_q) = (
            write_t(&self.key),
            Secret::new(write_values(&self.share)),
            Secret::new(write_values(&self.share_q)),
        );
        let others = others(&self.keys, self.party);
        let mut bytes = encode(&[
            VERSION,
            &self.name,
            self.committee.bytes(),
            &[self.party],
            self.key.matrix().rho(),
            &t,
            &image(&self.key),
            &self.origin,
            &share,
            &share_q,
            &others,
        ]);
        let closing = closing(&self.name, &bytes);
        bytes.extend_from_slice(&encode(&[&closing]));
        bytes
    }

    /// The stored share of these bytes, if it is whole, of this version and under this name, each part has
    /// its form, and the image computed from the stored rho and t equals the stored image.
    pub fn read(held: &Digest, bytes: &[u8]) -> Option<Self> {
        // The hash is tested first, since a test of form or range on a torn stored share could show a bit of
        // a secret. The hash depends on the secrets, so this one test covers all the bytes. Three length
        // bytes precede it.
        if bytes.len() < 67 {
            return None;
        }
        let last = &bytes[bytes.len() - 64..];
        if !same(last, &closing(held, &bytes[..bytes.len() - 67])) {
            return None;
        }
        let parts = parts_of(bytes)?;
        if parts[0].of(bytes) != VERSION {
            return None;
        }
        let (committee, party) = (Committee::read(parts[2].of(bytes))?, parts[3].of(bytes)[0]);
        let (share, share_q, others) = (parts[8].of(bytes), parts[9].of(bytes), parts[10].of(bytes));
        let named = parts[1].of(bytes) == &held[..];
        if !(named && others.len() == PAIR_KEY * (committee.n() - 1) && committee.holds(&[party])) {
            return None;
        }
        if !(fits(&[Vector::of::<Fp>(SHARE)], share) && fits(&[Vector::of::<Fq>(SHARE_Q)], share_q)) {
            return None;
        }
        let key = read_key(parts[4].of(bytes), parts[5].of(bytes))?;
        if &image(&key)[..] != parts[6].of(bytes) {
            return None;
        }
        let keys = with_own(others, party);
        let (share, share_q) = (read_back::<Fp>(share), read_back::<Fq>(share_q));
        let (origin, keys) = (parts[7].of(bytes).to_vec(), Arc::new(keys));
        let key_share = Self { name: *held, committee, party, key, origin, share, share_q, keys };
        // The values as held must give the stored hash again, since a fault may have changed the bytes after
        // the first test.
        let again = anew!(key_share.write());
        if same(&again[again.len() - last.len()..], last) { Some(key_share) } else { None }
    }

    /// The report of this stored share, of which there is exactly one.
    pub fn reported(&self) -> Vec<u8> {
        let (committee, t) = (self.committee.hash(), write_t(&self.key));
        encode(&[&committee, &self.name, self.key.matrix().rho(), &t, VERSION, &self.origin]).to_vec()
    }
}

/// What a party reports of a key, and what the coordinator needs of it to run batches.
pub struct Report {
    pub committee: Digest,
    pub name: Digest,
    pub key: PublicKey,
    /// The name of the old stored share, after a resharing.
    pub old: Option<Digest>,
}

/// The name in the last part of a report, if that part is empty or has the length of a name.
fn old_name(part: &[u8]) -> Option<Option<Digest>> {
    if part.is_empty() { Some(None) } else { Some(Some(digest(part)?)) }
}

impl Report {
    pub fn read(bytes: &[u8]) -> Option<Self> {
        let parts = spans(bytes, 6)?;
        if parts[4].of(bytes) != VERSION {
            return None;
        }
        let old = old_name(parts[5].of(bytes))?;
        let (committee, name) = (digest(parts[0].of(bytes))?, digest(parts[1].of(bytes))?);
        Some(Self { committee, name, key: read_key(parts[2].of(bytes), parts[3].of(bytes))?, old })
    }

    /// The report of these bytes, if it holds this committee's hash.
    pub fn on(committee: &Committee, bytes: &[u8]) -> Option<Self> {
        let report = Self::read(bytes)?;
        if report.committee == committee.hash() { Some(report) } else { None }
    }
}

/// The public key that a stock verifier takes, from the report of a key generation on the user's committee.
/// None if the bytes are no report or no committee, if the report names another committee, or if it comes
/// from a resharing.
pub fn public_key(report: &[u8], committee: &[u8]) -> Option<Vec<u8>> {
    let report = Report::on(&Committee::read(committee)?, report)?;
    if report.old.is_none() { Some(report.key.bytes().to_vec()) } else { None }
}

/// The public key from the report of a resharing to the user's committee. The user gives the report under
/// which it already trusts the key, and gets None unless the new report names that stored share as its origin
/// and holds the same key.
pub fn reshared_key(report: &[u8], committee: &[u8], trusted: &[u8]) -> Option<Vec<u8>> {
    let (trusted, report) = (Report::read(trusted)?, Report::on(&Committee::read(committee)?, report)?);
    if report.old? == trusted.name && key_hash(&report.key) == key_hash(&trusted.key) {
        Some(report.key.bytes().to_vec())
    } else {
        None
    }
}

/// The name of the stored shares of a reported key, under which operators approve messages.
pub fn key_share_name(report: &[u8]) -> Option<Digest> {
    Some(Report::read(report)?.name)
}
