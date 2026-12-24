//! The member list, and what the parties derive from it.
use crate::challenge::first_column;
use crate::commit::{LIST, RHO, digest_from, salt_from};
use crate::hash::{g, matrix};
use crate::params::{Row, row};
use crate::vector::VecK;
use crate::{Abort, Digest};
use mldsa::{Matrix, Set};

/// Bytes before the keys.
const HEAD: usize = 11;

/// The number in the eight bytes from place at, low end first.
pub fn number_at(bytes: &[u8], at: usize) -> u64 {
    let mut x: u64 = 0;
    for i in 0..8 {
        x |= (bytes[at + i] as u64) << (8 * i);
    }
    x
}

/// Appends a number as eight bytes, low end first.
pub fn put_number(out: &mut Vec<u8>, x: u64) {
    for i in 0..8u32 {
        out.push((x >> (8 * i)) as u8);
    }
}

/// A threshold, an end date and one identity key for each party. Parties are numbered from 1.
pub struct List {
    /// The parameter set of the identity keys.
    pub set: Set,
    /// The threshold.
    pub t: usize,
    /// The number of parties.
    pub n: usize,
    /// No key made under this list is valid after this date.
    pub not_after: u64,
    /// The hash of the encoded list.
    pub hash: Digest,
    /// The encoded list.
    pub bytes: Vec<u8>,
}

fn equal_at(bytes: &[u8], a: usize, b: usize, len: usize) -> bool {
    let mut same = true;
    let mut i = 0;
    while same && i < len {
        same = bytes[a + i] == bytes[b + i];
        i += 1;
    }
    same
}

/// Whether key i differs from all earlier keys.
fn is_new(bytes: &[u8], i: usize, len: usize) -> bool {
    let mut new = true;
    for j in 0..i {
        if equal_at(bytes, HEAD + len * i, HEAD + len * j, len) {
            new = false;
        }
    }
    new
}

/// Whether T and N fit a byte each, and each key has the length of its set.
fn encodable(set: Set, t: usize, keys: &[Vec<u8>]) -> bool {
    let mut good = t < 256 && keys.len() < 256;
    for i in 0..keys.len() {
        if keys[i].len() != set.pk_len() {
            good = false;
        }
    }
    good
}

impl List {
    /// Encodes a list. It gives no bytes if T or N passes 255 or a key has a wrong length. [List::decode] tests the rest.
    pub fn encode(set: Set, t: usize, not_after: u64, keys: &[Vec<u8>]) -> Vec<u8> {
        if !encodable(set, t, keys) {
            return Vec::new();
        }
        let mut out = Vec::new();
        out.push(match set {
            Set::MlDsa44 => 44,
            Set::MlDsa65 => 65,
            Set::MlDsa87 => 87,
        });
        out.push(t as u8);
        out.push(keys.len() as u8);
        put_number(&mut out, not_after);
        for i in 0..keys.len() {
            out.extend_from_slice(&keys[i]);
        }
        out
    }

    /// Decodes a list of 2 <= T <= N <= 128 with keys of ML-DSA-65 or ML-DSA-87, and hashes it under label.
    pub fn decode_under(label: &[u8], bytes: &[u8]) -> Result<List, Abort> {
        if bytes.len() < HEAD {
            return Err(Abort::Malformed);
        }
        let set = match bytes[0] {
            65 => Set::MlDsa65,
            87 => Set::MlDsa87,
            _ => return Err(Abort::Malformed),
        };
        let t = bytes[1] as usize;
        let n = bytes[2] as usize;
        let len = set.pk_len();
        if t < 2 || n < t || n > 128 || bytes.len() != HEAD + n * len {
            return Err(Abort::Malformed);
        }
        let hash = digest_from(&g(label, bytes, 64), 0);
        Ok(List { set, t, n, not_after: number_at(bytes, 3), hash, bytes: bytes.to_vec() })
    }

    /// Decodes a list of Nilas. It does not test that the keys differ.
    pub fn decode(bytes: &[u8]) -> Result<List, Abort> {
        List::decode_under(&LIST, bytes)
    }

    /// The identity key of a party from 1 to N, and no bytes for another number.
    pub fn key(&self, party: u8) -> &[u8] {
        if party == 0 || party as usize > self.n {
            return &self.bytes[..0];
        }
        let len = self.set.pk_len();
        let at = HEAD + len * (party as usize - 1);
        &self.bytes[at..at + len]
    }

    /// Whether all keys differ. Groups and the test of a certificate ask for this, since T places must mean T holders.
    pub fn distinct(&self) -> bool {
        let mut good = true;
        for i in 0..self.n {
            if !is_new(&self.bytes, i, self.set.pk_len()) {
                good = false;
            }
        }
        good
    }

    /// Whether the numbers rise and lie in 1 to N.
    pub fn rising(&self, parties: &[u8]) -> bool {
        let mut good = true;
        let mut last = 0;
        for j in 0..parties.len() {
            let p = parties[j] as usize;
            if p <= last || p > self.n {
                good = false;
            }
            last = p;
        }
        good
    }
}

/// The place of a party in a set.
pub fn place_of(parties: &[u8], party: u8) -> Option<usize> {
    let mut place = None;
    for j in 0..parties.len() {
        if parties[j] == party {
            place = Some(j);
        }
    }
    place
}

/// The one matrix that all keys of a deployment share.
pub struct Basis {
    /// Its seed, the hash of the deployment's domain.
    pub rho: [u8; 32],
    /// ExpandA of the seed.
    pub a: Matrix,
    /// The first column, out of the transform.
    pub column: VecK,
}

impl Basis {
    /// The matrix whose seed is G under this label on the domain.
    pub fn under(label: &[u8], domain: &[u8]) -> Basis {
        let rho = salt_from(&g(label, domain, 32), 0);
        let a = matrix(&rho);
        let column = first_column(&a);
        Basis { rho, a, column }
    }
}

/// What parties and the coordinator hold for all keys of one list. No call changes it.
pub struct Group {
    pub(crate) list: List,
    pub(crate) row: Row,
    pub(crate) basis: Basis,
}

impl Group {
    /// Decodes the list, refuses it if a key stands twice, and expands the matrix. domain is drawn once for a
    /// deployment, by a coin toss or a public beacon, and each party keeps it in its own settings. Verifiers do not
    /// need it.
    pub fn new(list: &[u8], domain: &[u8; 32]) -> Result<Group, Abort> {
        let list = List::decode(list)?;
        if !list.distinct() {
            return Err(Abort::Malformed);
        }
        Ok(Group::from_list(list, domain))
    }

    /// The same for a list in which a key may stand twice. It serves only designs with vouches of their own that name
    /// the place of the signer.
    pub fn of(list: &[u8], domain: &[u8; 32]) -> Result<Group, Abort> {
        let list = List::decode(list)?;
        Ok(Group::from_list(list, domain))
    }

    fn from_list(list: List, domain: &[u8; 32]) -> Group {
        let row = row(list.t);
        Group { list, row, basis: Basis::under(&RHO, domain) }
    }

    /// The member list.
    pub fn list(&self) -> &List {
        &self.list
    }

    /// The parameters for its threshold.
    pub fn row(&self) -> &Row {
        &self.row
    }

    /// The matrix.
    pub fn basis(&self) -> &Basis {
        &self.basis
    }
}

/// A caller reads a group, and cannot write to it.
///
/// ~~~
/// fn read(group: &nilas::list::Group) -> (usize, u32, u8) {
///     (group.list().t, group.row().budget, group.basis().rho[0])
/// }
/// ~~~
///
/// ~~~compile_fail,E0616
/// fn lower(group: &mut nilas::list::Group) {
///     group.list.t = 1;
/// }
/// ~~~
///
/// ~~~compile_fail,E0616
/// fn widen(group: &mut nilas::list::Group) {
///     group.row.budget += 1;
/// }
/// ~~~
///
/// ~~~compile_fail,E0616
/// fn rename(group: &mut nilas::list::Group) {
///     group.basis.rho[0] = 0;
/// }
/// ~~~
#[cfg(doctest)]
struct Fixed;
