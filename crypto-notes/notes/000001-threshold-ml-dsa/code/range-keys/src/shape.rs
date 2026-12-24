//! The sizes of a session, from the list and three numbers.
use crate::Abort;
use crate::label::{LIST, RHO};
use crate::wire::packed;
use nilas::challenge::OFFSETS;
use nilas::draw::Weights;
use nilas::list::{Basis, List};
use nilas::params::{Row, row};
use nilas::suite::{TAU, WORST};
use nilas::vector::{K, Q_BITS, packed_len};

/// The revision of the protocol. A build that changes a step, or a constant outside [Group::rule], takes another one.
pub const REVISION: u8 = 1;
/// Values in a seed and in an opening.
pub const SEED: usize = 17;
/// Bytes of a seed or an opening, at three bytes a value.
pub const SEED_LEN: usize = 3 * SEED;
/// Dealt values of a lot: the seed, the opening and the first part of the short vector.
pub const LOT: usize = 2 * SEED + 1280;
/// Repeats of the degree test.
pub const DEGREE_TESTS: usize = 8;
/// Repeats of the test on spares.
pub const SPOT_TESTS: usize = 2;
/// Bytes of an encapsulation key.
pub const EK_LEN: usize = 1568;
/// Bytes of a ciphertext.
pub const CT_LEN: usize = 1568;
/// Bytes of a one-time key of ML-DSA-87.
pub const ONCE_LEN: usize = 2592;
/// Bytes of the seal on a header: the one-time key, then its signature.
pub const SEAL_LEN: usize = ONCE_LEN + 4627;
/// Bytes of stack that a step on secrets overwrites when it ends.
pub const STACK: usize = 131072;
/// Bytes of a tag.
pub const TAG_LEN: usize = 32;

/// What parties and the coordinator hold for all keys of one list.
pub struct Group {
    /// The member list, whose threshold is f + 1.
    pub(crate) list: List,
    /// Nilas's row for that threshold.
    pub(crate) row: Row,
    /// The matrix.
    pub(crate) basis: Basis,
    /// The number of parties.
    pub(crate) n: usize,
    /// The most corrupt parties borne.
    pub(crate) f: usize,
}

/// Appends six weights, four bytes each.
fn put_weights(out: &mut Vec<u8>, weights: &Weights) {
    for m in 0..6 {
        out.extend_from_slice(&(weights[m] as u32).to_le_bytes());
    }
}

impl Group {
    /// Decodes the list and expands the matrix of the deployment, which draws its domain once.
    pub fn new(domain: &[u8; 32], list: &[u8]) -> Result<Group, Abort> {
        let list = match List::decode_under(&LIST, list) {
            Ok(list) => list,
            Err(_) => return Err(Abort::Malformed),
        };
        let n = list.n;
        let f = (n - 1) / 3;
        if n < 4 || list.t != f + 1 || !list.distinct() {
            return Err(Abort::List);
        }
        Ok(Group { row: row(list.t), list, basis: Basis::under(&RHO, domain), n, f })
    }

    /// The member list.
    pub fn list(&self) -> &List {
        &self.list
    }

    /// The row of parameters.
    pub fn row(&self) -> &Row {
        &self.row
    }

    /// The seed of the matrix.
    pub fn rho(&self) -> &[u8; 32] {
        &self.basis.rho
    }

    /// The number of parties.
    pub fn n(&self) -> usize {
        self.n
    }

    /// The most corrupt parties borne.
    pub fn f(&self) -> usize {
        self.f
    }

    /// What a state keeps in order to refuse another group: the seed of the matrix and the hash of the list.
    pub fn name(&self) -> [u8; 96] {
        let mut out = [0; 96];
        out[..32].copy_from_slice(&self.basis.rho);
        out[32..].copy_from_slice(&self.list.hash);
        out
    }

    /// The revision, the numbers of the row, and the constants that fix a challenge and its worst charge. It enters the
    /// name of each session, so that builds which differ in it share none.
    pub fn rule(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.push(REVISION);
        put_weights(&mut out, &self.row.s1);
        put_weights(&mut out, &self.row.s2);
        put_weights(&mut out, &self.row.y1);
        put_weights(&mut out, &self.row.y2);
        out.extend_from_slice(&self.row.w_bits.to_le_bytes());
        out.extend_from_slice(&self.row.radius.to_le_bytes());
        out.extend_from_slice(&self.row.budget.to_le_bytes());
        out.extend_from_slice(&(OFFSETS as u32).to_le_bytes());
        out.extend_from_slice(&(TAU as u32).to_le_bytes());
        out.extend_from_slice(&(WORST as u32).to_le_bytes());
        out
    }

    /// The size of a quorum.
    pub fn quorum(&self) -> usize {
        self.n - self.f
    }

    /// Whether party l is among the f parties that follow dealer i in cyclic order. It is false for a number above N,
    /// and 0 reads as N.
    pub fn streams(&self, i: usize, l: usize) -> bool {
        if i > self.n || l > self.n {
            return false;
        }
        let ahead = (l + self.n - i) % self.n;
        ahead >= 1 && ahead <= self.f
    }

    /// The points that fix the polynomials of dealer i: zero, and the f parties that follow it.
    pub fn base(&self, i: usize) -> Vec<u32> {
        let mut points = Vec::new();
        points.push(0);
        for j in 0..self.f {
            points.push(((i + j) % self.n + 1) as u32);
        }
        points
    }

    /// Bytes of a header: two digests, N leaves and the scores at the base.
    pub fn header_len(&self) -> usize {
        128 + 64 * self.n + packed(DEGREE_TESTS * (self.f + 1))
    }

    /// Bytes of the body of a nonce lot.
    pub fn nonce_body_len(&self) -> usize {
        packed_len(K, self.row.w_bits)
    }
}

/// Bytes of the body of a key lot.
pub const KEY_BODY_LEN: usize = packed_len(K, Q_BITS);

/// How many nonces a key should have, and how many lots of each dealer are opened as a test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Nonces wanted.
    pub nonces: usize,
    /// Spare nonce lots of a dealer.
    pub spare_nonces: usize,
    /// Spare key lots of a dealer.
    pub spare_keys: usize,
}

impl Shape {
    /// The default: 1,024 nonces, or the budget over 64 if that is less, so that the ledger has room to spare.
    pub fn standard(group: &Group) -> Shape {
        let room = (group.row.budget / 64) as usize;
        Shape::new(if room < 1024 { room } else { 1024 })
    }

    /// The default for a number of nonces.
    pub fn new(nonces: usize) -> Shape {
        Shape { nonces, spare_nonces: 48, spare_keys: 15 }
    }

    /// Four, two and two bytes.
    pub fn encode(&self) -> [u8; 8] {
        let a = (self.nonces as u32).to_le_bytes();
        let b = (self.spare_nonces as u16).to_le_bytes();
        let c = (self.spare_keys as u16).to_le_bytes();
        [a[0], a[1], a[2], a[3], b[0], b[1], c[0], c[1]]
    }

    /// Whether the nonces lie within the row's cap, and the spares below 1,024.
    pub fn fits(&self, group: &Group) -> bool {
        self.nonces >= 1
            && self.nonces <= group.row.cap as usize
            && self.spare_nonces < 1024
            && self.spare_keys < 1024
    }

    /// Key lots of a dealer. They take the first numbers.
    pub fn key_lots(&self) -> usize {
        1 + self.spare_keys
    }

    /// Nonce lots that a dealer keeps.
    pub fn kept(&self, group: &Group) -> usize {
        (self.nonces * (group.f + 1) + group.n - 1) / group.n
    }

    /// All lots of a dealer.
    pub fn lots(&self, group: &Group) -> usize {
        self.key_lots() + self.kept(group) + self.spare_nonces
    }

    /// Spare lots of a dealer.
    pub fn spares(&self) -> usize {
        self.spare_keys + self.spare_nonces
    }

    /// Values that a dealer shares: its lots, then the masks of the degree test.
    pub fn values(&self, group: &Group) -> usize {
        LOT * self.lots(group) + DEGREE_TESTS
    }

    /// The place of the body of lot a among a dealer's bodies. At the number of lots it is their length.
    pub fn body_at(&self, group: &Group, a: usize) -> usize {
        if a < self.key_lots() {
            KEY_BODY_LEN * a
        } else {
            KEY_BODY_LEN * self.key_lots() + group.nonce_body_len() * (a - self.key_lots())
        }
    }

    /// The nonces that p passing dealers give.
    pub fn usable(&self, group: &Group, p: usize) -> usize {
        let most = p * self.kept(group) / (group.f + 1);
        if most < self.nonces { most } else { self.nonces }
    }
}
