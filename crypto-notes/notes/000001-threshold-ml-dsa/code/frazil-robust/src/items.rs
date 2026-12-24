//! What a batch names and gives, and what its preparers fix.
use crate::Abort;
use crate::Group;
use crate::Profile;
use crate::letter::Reader;
use frazil::items::MOST;
use frazil::sources;
pub use frazil::view::Name;
use seed_engine::Set;
use seed_engine::firm::tally::Birth;
use seed_engine::hash::Digest;
use seed_engine::program::members;
use zeroize::Zeroize;

/// Bytes of the body of a request.
pub const BODY: usize = 39;

/// The body of a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    /// The attempts.
    pub attempts: usize,
    /// The kits.
    pub kits: usize,
    /// The coins.
    pub coins: usize,
    /// Whether the tables run on short circuits.
    pub short: bool,
    /// The bytes that an honest coordinator draws after it has all salts.
    pub late: [u8; 32],
}

impl Order {
    /// Three counts of two bytes, one byte for the circuits and the late bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(BODY);
        out.extend_from_slice(&(self.attempts as u16).to_le_bytes());
        out.extend_from_slice(&(self.kits as u16).to_le_bytes());
        out.extend_from_slice(&(self.coins as u16).to_le_bytes());
        out.push(self.short as u8);
        out.extend_from_slice(&self.late);
        out
    }

    /// Malformed for another form, and Order for counts out of bounds.
    pub fn decode(b: &[u8]) -> Result<Order, Abort> {
        let (mut r, mut late) = (Reader(0), [0; 32]);
        let (attempts, kits) = (r.number(b, 2)?, r.number(b, 2)?);
        let (coins, short) = (r.number(b, 2)?, r.number(b, 1)?);
        late.copy_from_slice(r.take(b, 32)?);
        r.end(b)?;
        let out = Order { attempts, kits, coins, short: short == 1, late };
        if short > 1 {
            Err(Abort::Malformed)
        } else if out.fits() {
            Ok(out)
        } else {
            Err(Abort::Order)
        }
    }

    /// Whether the counts are in bounds.
    pub fn fits(&self) -> bool {
        self.attempts <= MOST[0]
            && self.kits <= MOST[1]
            && self.coins <= MOST[2]
            && self.attempts + self.kits > 0
    }
}

/// What fixes the name and the program of a batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Source {
    /// The request, with digests.
    pub birth: Birth,
    /// Its body.
    pub order: Order,
    /// Its name.
    pub rid: Digest,
    /// The slots of its items, M - 2f.
    pub slots: usize,
}

impl Source {
    /// Order unless 2f + 1 or more holders prepare, under this key.
    pub fn new(group: &Group, birth: Birth) -> Result<Source, Abort> {
        let (p, m) = (&group.profile, birth.preparers.count_ones() as usize);
        let order = Order::decode(&birth.body)?;
        if birth.kid != group.kid || birth.setup != group.setup || birth.preparers & !p.all() != 0 || m < p.t
        {
            return Err(Abort::Order);
        }
        Ok(Source { rid: birth.rid(), birth, order, slots: m - 2 * p.f })
    }

    /// Bytes of its form in a case.
    pub const BYTES: usize = 132 + BODY;

    /// The preparers.
    pub fn preparers(&self) -> Set {
        self.birth.preparers
    }

    /// The slot of an attempt or a kit.
    pub fn slot(&self, index: usize) -> usize {
        index % self.slots
    }

    /// The panel of a part of an attempt: an arc among the preparers. That of part 1 holds that of part 0.
    pub fn panel(&self, p: &Profile, part: usize, attempt: usize) -> Set {
        let (all, mut out) = (members(self.preparers()), 0);
        for i in 0..p.panels[part] {
            out |= 1 << all[(attempt + i) % all.len()];
        }
        out
    }
}

/// The numbers under count.
pub fn upto(count: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(i);
    }
    out
}

/// The block of the noise key of holder j for an attempt.
pub fn noise_key(attempt: usize, j: usize) -> usize {
    sources::attempt(attempt) + sources::LABELS + 2 * j
}

/// The block of the term key of the holders j < l for an attempt.
pub fn term_key(attempt: usize, j: usize, l: usize) -> usize {
    sources::attempt(attempt) + sources::LABELS + 64 + 2 * (32 * j + l)
}

/// The public terms of a kit: the reply e_o, and those of the places that keep its verdict bits.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Told {
    /// e_o.
    pub shown: u32,
    /// Bit j is the reply under the mask of b_j.
    pub kept: u128,
}

/// What a party keeps of an attempt.
#[derive(Default)]
pub struct Attempt {
    /// The point of each place of mu in its lane.
    pub lanes: Vec<u32>,
    /// The points of the scaled u modulo P.
    pub u: Vec<u64>,
    /// The reply e_u.
    pub shown: Vec<u32>,
}

impl Drop for Attempt {
    fn drop(&mut self) {
        self.lanes.zeroize();
        self.u.zeroize();
    }
}

/// What a party keeps of a kit.
#[derive(Default)]
pub struct Kit {
    /// The point of the mask modulo P.
    pub mask: u64,
    /// The points in E of the verdict bits.
    pub bits: Vec<u8>,
    /// The public terms.
    pub told: Told,
}

impl Drop for Kit {
    fn drop(&mut self) {
        self.mask.zeroize();
        self.bits.zeroize();
    }
}
