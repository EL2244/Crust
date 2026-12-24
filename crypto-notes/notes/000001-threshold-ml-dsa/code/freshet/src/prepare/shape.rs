//! The sizes of a session.
use crate::members::Members;
use crate::setting::{LOCKS, Setting};
use crate::table::Terms;
use crate::{Abort, SIG_LEN};
use nilas::list::Basis;
use nilas::vector::{K, Q_BITS, packed_len};
use range_keys::wire::packed;

/// Values in a seed, an opening of a key lot and a master.
pub const SEED: usize = 17;
/// The same at three bytes a value.
pub const SEED_LEN: usize = 3 * SEED;
/// Bytes of the opening of a nonce lot.
pub const OPENING_LEN: usize = 48;
/// Values mod q in the points of the four polynomials of a view.
pub const VIEW: usize = 9 * LOCKS;
/// Repeats of the test at degree f, on which safety rests.
pub const LOW_TESTS: usize = 16;
/// Repeats of the test at degree e.
pub const HIGH_TESTS: usize = 10;
/// Repeats of the test on spares.
pub const SPOT_TESTS: usize = 2;
/// The values of low degree that share one weight of the first kind.
pub const CHUNK: usize = 128;
/// Bytes of an encapsulation key, and of a ciphertext.
pub const KEM_LEN: usize = 1568;
/// Bytes of a one-time key of ML-DSA-87.
pub const ONCE_LEN: usize = 2592;
/// Bytes of the seal on a header: the one-time key, then its signature.
pub const SEAL_LEN: usize = ONCE_LEN + 4627;
/// Bytes of a tag of an echo.
pub const ECHO_LEN: usize = 32;
/// Bytes of the digest of one lot's points, and of the root over them.
pub const LEAF_LEN: usize = 48;
/// Bytes of the body of a key lot.
pub const KEY_BODY_LEN: usize = packed_len(K, Q_BITS);

/// What parties and the coordinator hold for all sessions of one committee.
pub struct Group {
    /// The parameters.
    pub setting: Setting,
    /// The identity keys.
    pub members: Members,
    /// The matrix.
    pub basis: Basis,
}

impl Group {
    /// Expands the matrix of the deployment, which draws its domain once.
    pub fn new(setting: &Setting, members: Members, domain: &[u8; 32]) -> Group {
        Group { setting: setting.clone(), members, basis: Basis::under(b"freshet/rho", domain) }
    }

    /// What a state keeps in order to refuse another group.
    pub fn name(&self) -> [u8; 96] {
        let mut out = [0; 96];
        out[..32].copy_from_slice(&self.basis.rho);
        out[32..].copy_from_slice(&self.members.hash);
        out
    }

    /// Whether party l is among the f parties that follow dealer i in cyclic order.
    pub fn streams(&self, i: usize, l: usize) -> bool {
        let ahead = (l + self.setting.n - i) % self.setting.n;
        ahead >= 1 && ahead <= self.setting.f
    }

    fn followed(&self, mut points: Vec<u32>, i: usize) -> Vec<u32> {
        for j in 0..self.setting.f {
            points.push(((i + j) % self.setting.n + 1) as u32);
        }
        points
    }

    /// The points that fix the polynomials of degree f of dealer i: zero, and the f parties that follow it.
    pub fn low_base(&self, i: usize) -> Vec<u32> {
        self.followed(vec![0; 1], i)
    }

    /// The points that fix its polynomials of degree e: the slots, and the same parties.
    pub fn high_base(&self, i: usize) -> Vec<u32> {
        let mut points = Vec::new();
        for s in 0..self.setting.slots {
            points.push(self.setting.slot(s));
        }
        self.followed(points, i)
    }

    /// The place of the roots in a header, after two digests and N digests of parcels.
    pub fn roots_at(&self) -> usize {
        128 + 64 * self.setting.n
    }

    /// The place of the scores in a header.
    pub fn scores_at(&self) -> usize {
        self.roots_at() + LEAF_LEN * self.setting.n
    }

    /// The scores in a header.
    pub fn scores(&self) -> usize {
        LOW_TESTS * (self.setting.f + 1) + HIGH_TESTS * (self.setting.degree + 1)
    }

    /// Bytes of a header.
    pub fn header_len(&self) -> usize {
        self.scores_at() + packed(self.scores())
    }

    /// Values in a share of five ring elements.
    pub fn width(&self) -> usize {
        256 * self.setting.groups
    }

    /// Bytes by which the request of round 3 shows one party: its digests, its key for the dealer, its signature.
    pub fn shown_join_len(&self) -> usize {
        64 * self.setting.n + KEM_LEN + SIG_LEN
    }

    /// Whether the numbers rise and name parties.
    pub fn rising(&self, parties: &[u8]) -> bool {
        let mut good = true;
        let mut last = 0;
        for j in 0..parties.len() {
            if parties[j] <= last || parties[j] as usize > self.setting.n {
                good = false;
            }
            last = parties[j];
        }
        good
    }
}

/// The views of a session, and how many lots of each dealer are opened as a test.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    /// The note of the terms.
    pub note: Vec<u8>,
    /// The first view.
    pub first: u64,
    /// The number of views.
    pub views: usize,
    /// The views of one key.
    pub span: usize,
    /// Spare nonce lots of a dealer.
    pub spare_nonces: usize,
    /// Spare lots of a dealer for each key.
    pub spare_keys: usize,
    /// The number of the attempt at this session.
    pub attempt: u8,
}

impl Shape {
    /// The first attempt, with the default numbers of spares.
    pub fn new(note: &[u8], first: u64, views: usize, span: usize) -> Shape {
        Shape { note: note.to_vec(), first, views, span, spare_nonces: 48, spare_keys: 15, attempt: 0 }
    }

    /// The terms with these keys.
    pub fn terms(&self, keys: Vec<u8>) -> Terms {
        Terms { note: self.note.clone(), first: self.first, views: self.views, span: self.span, keys }
    }

    /// The terms with no key, the two numbers of spares in two bytes each, and the attempt.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.terms(Vec::new()).encode();
        out.extend_from_slice(&(self.spare_nonces as u16).to_be_bytes());
        out.extend_from_slice(&(self.spare_keys as u16).to_be_bytes());
        out.push(self.attempt);
        out
    }

    /// Passes if all numbers are in range. The calls below take a shape that fits.
    pub fn fits(&self, group: &Group) -> Result<(), Abort> {
        Terms::count(&group.setting, self.first, self.views, self.span)?;
        if !group.members.fit(&group.setting)
            || self.note.is_empty()
            || self.note.len() > 255
            || self.spare_nonces >= 1024
            || self.spare_keys >= 1024
        {
            return Err(Abort::Malformed);
        }
        Ok(())
    }

    /// The number of keys.
    pub fn keys(&self) -> usize {
        (self.views + self.span - 1) / self.span
    }

    /// Key lots of a dealer. They take the first numbers.
    pub fn key_lots(&self) -> usize {
        self.keys() * (1 + self.spare_keys)
    }

    /// Nonce lots that a dealer keeps.
    pub fn kept(&self, group: &Group) -> usize {
        (self.views * (group.setting.f + 1) + group.setting.n - 1) / group.setting.n
    }

    /// All lots of a dealer.
    pub fn lots(&self, group: &Group) -> usize {
        self.key_lots() + self.kept(group) + self.spare_nonces
    }

    /// Spare lots of a dealer.
    pub fn spares(&self) -> usize {
        self.keys() * self.spare_keys + self.spare_nonces
    }

    /// The values of degree f that round 6 opens for a dealer: the seeds of its spares, then the openings of its
    /// spare key lots.
    pub fn opened(&self) -> usize {
        SEED * (self.spares() + self.keys() * self.spare_keys)
    }

    /// The nonces that this many passing dealers give.
    pub fn nonces(&self, group: &Group, passing: usize) -> usize {
        let room = passing * self.kept(group) / (group.setting.f + 1);
        if room < self.views { room } else { self.views }
    }

    /// The place of the openings among the values of degree f, after the seeds.
    pub fn openings_at(&self, group: &Group) -> usize {
        SEED * self.lots(group)
    }

    /// The place of the master.
    pub fn master_at(&self, group: &Group) -> usize {
        self.openings_at(group) + SEED * self.key_lots()
    }

    /// The place of the rows of the locks.
    pub fn locks_at(&self, group: &Group) -> usize {
        self.master_at(group) + SEED
    }

    /// The values of degree f, with their masks at the end.
    pub fn low(&self, group: &Group) -> usize {
        self.locks_at(group) + VIEW * self.views + LOW_TESTS
    }

    /// The values of degree e, with their masks at the end.
    pub fn high(&self, group: &Group) -> usize {
        group.width() * self.lots(group) + HIGH_TESTS
    }

    /// The place of the body of lot a. At the number of lots it is the place of the listed openings.
    pub fn body_at(&self, group: &Group, a: usize) -> usize {
        if a < self.key_lots() {
            KEY_BODY_LEN * a
        } else {
            KEY_BODY_LEN * self.key_lots() + packed_len(K, group.setting.bits) * (a - self.key_lots())
        }
    }

    /// The place of the listed opening of nonce lot a. At the number of lots it is the length of the back.
    pub fn listed_at(&self, group: &Group, a: usize) -> usize {
        self.body_at(group, self.lots(group)) + OPENING_LEN * (a - self.key_lots())
    }

    /// Bytes of the part of a dealing that all parties read: header, seal and the digests of the key lots.
    pub fn front_len(&self, group: &Group) -> usize {
        group.header_len() + SEAL_LEN + 64 * self.key_lots()
    }

    /// Bytes that l gets from dealer i alone: the ciphertext, and the item unless l reads a stream.
    pub fn parcel_len(&self, group: &Group, i: usize, l: usize) -> usize {
        if group.streams(i, l) { KEM_LEN } else { KEM_LEN + packed(self.low(group) + self.high(group)) }
    }

    /// Bytes by which a party shows its points of one dealer's spares.
    pub fn showing_len(&self, group: &Group) -> usize {
        LEAF_LEN * self.lots(group) + (32 + group.setting.share_len()) * self.spares()
    }
}
