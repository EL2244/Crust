//! Profiles, parts with their trees, codes and turns.
use crate::Abort;
use seed_engine::Set;
use seed_engine::keys::Terms;
use seed_engine::program::members;

/// The version of the programs, which each kid names through the profile.
const VERSION: u8 = 1;
/// G = 2 gamma_2.
pub const G: u32 = 523776;
/// gamma_1.
pub const GAMMA1: u32 = 1 << 19;
/// beta.
pub const BETA: u32 = 196;
/// Bits of a summand of a gate.
pub const GATE_BITS: usize = 10;
/// Places of the low part, and of a gate.
pub const LOW: usize = 1536;
/// Coefficients of the key, those of s_1 first.
pub const KEY: usize = 2816;
/// Entries of the table A of a slot.
pub const HIGH_ENTRIES: usize = 34;
/// Entries of B.
pub const LOW_ENTRIES: usize = 32;
/// The most new parts of one kind, attempts or gates of a batch.
pub const MOST: usize = 64;
// Counts take one byte.
const _: () = assert!(MOST <= 255);
/// The most attempts of a run.
pub const MOST_AT_ONCE: usize = 16;

/// The three parts of an attempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The low part w.
    Low,
    /// The kept part K, the first three polynomials of the nonce.
    Kept,
    /// The fresh part F, the other two.
    Fresh,
}

/// The shape of a part. Place n is the pair (h, iota) with n = h 2^inner + iota.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Places.
    pub places: usize,
    /// Slots of the test, J.
    pub slots: usize,
    /// Bits of iota.
    pub inner: usize,
    /// Bits of h.
    pub outer: usize,
    /// The levels below the root.
    pub levels: usize,
    /// The children of a node, level by level from the blocks of eight places up to the root, and then zeros.
    pub fans: [usize; 5],
    /// The caps of the blocks and of the nodes below the root, and then zeros.
    pub caps: [usize; 5],
    /// The caps of the first 1, 2, ... children of the root, and then zeros.
    pub prefixes: [usize; 6],
}

impl Kind {
    /// Its shape.
    pub fn shape(self) -> Shape {
        match self {
            Kind::Low => Shape {
                places: LOW,
                slots: 26,
                inner: 6,
                outer: 5,
                levels: 4,
                fans: [2, 2, 2, 4, 6],
                caps: [8, 9, 11, 12, 17],
                prefixes: [17, 20, 23, 25, 26, 26],
            },
            Kind::Kept => Shape {
                places: 768,
                slots: 17,
                inner: 5,
                outer: 5,
                levels: 4,
                fans: [2, 2, 2, 4, 3],
                caps: [7, 8, 10, 11, 14],
                prefixes: [14, 17, 17, 0, 0, 0],
            },
            Kind::Fresh => Shape {
                places: 512,
                slots: 15,
                inner: 5,
                outer: 4,
                levels: 3,
                fans: [2, 2, 4, 4, 0],
                caps: [7, 8, 9, 12, 0],
                prefixes: [12, 14, 15, 15, 0, 0],
            },
        }
    }
}

impl Shape {
    /// The values of h.
    pub fn rows(&self) -> usize {
        self.places >> self.inner
    }

    /// The fans, the caps and the caps of prefixes without the zeros, for tests.
    #[cfg(any(test, feature = "lab"))]
    pub fn lists(&self) -> (&[usize], &[usize], &[usize]) {
        (&self.fans[..=self.levels], &self.caps[..=self.levels], &self.prefixes[..self.fans[self.levels]])
    }
}

/// A circulant code on as many dealers as it has lines: x_1 + X^shift prod (1 + sign X^e) (x_2 + X^r x_3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Circulant {
    /// Dealers and lines.
    pub size: usize,
    /// The shift.
    pub shift: usize,
    /// r, if there is a third vector.
    pub third: Option<usize>,
    /// The number of factors.
    pub count: usize,
    /// The factors: e, and whether the sign is minus. Those from count on are not read.
    pub factors: [(usize, bool); 3],
}

/// A code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    /// f leaders and their set.
    Leaders(usize),
    /// A circulant code.
    Circulant(Circulant),
}

impl Code {
    /// The code for f corrupt parties among m preparers.
    pub fn of(f: usize, m: usize) -> Option<Code> {
        let (size, shift, third, count, factors) = match f {
            1..=3 => return Some(Code::Leaders(f)),
            4 => (9, 8, None, 2, [(6, false), (2, false), (0, false)]),
            5 => (11, 1, None, 3, [(1, false), (1, false), (3, false)]),
            6 => (13, 2, None, 3, [(1, false), (1, false), (3, false)]),
            7 => (15, 2, Some(3), 2, [(1, false), (2, true), (0, false)]),
            8 if m < 25 => (17, 15, Some(16), 2, [(4, true), (6, true), (0, false)]),
            8 => (25, 23, None, 3, [(5, false), (18, true), (6, true)]),
            12 => (25, 15, Some(10), 3, [(23, false), (16, false), (22, false)]),
            _ => return None,
        };
        Some(Code::Circulant(Circulant { size, shift, third, count, factors }))
    }

    /// The lines of a group.
    pub fn lines(&self) -> usize {
        match self {
            Code::Leaders(_) => 1,
            Code::Circulant(c) => c.size,
        }
    }

    /// The leaders of a line, or none.
    pub fn leaders(&self) -> usize {
        match self {
            Code::Leaders(f) => *f,
            Code::Circulant(_) => 0,
        }
    }

    /// The dealers of a group.
    pub fn dealers(&self) -> usize {
        match self {
            Code::Leaders(f) => *f,
            Code::Circulant(c) => c.size,
        }
    }

    /// The words that the chain of adders takes: f + 1 summands, or the vectors x_1, x_2 and x_3.
    pub fn words(&self) -> usize {
        match self {
            Code::Leaders(f) => f + 1,
            Code::Circulant(c) => 2 + c.third.is_some() as usize,
        }
    }
}

/// The profile of a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    /// Holders.
    pub n: usize,
    /// The most corrupt holders.
    pub f: usize,
    /// Preparers of a batch.
    pub m: usize,
    /// Online parties of a run.
    pub t: usize,
    /// Approvers of a run.
    pub approvers: usize,
    /// Slots of the engine.
    pub slots: usize,
    /// Whether batches name the online set if t is under m.
    pub fixed: bool,
    /// Whether runs take the schedule among 3f + 1, and batches have no folds.
    pub flat: bool,
    /// Whether a round of approval comes first.
    pub approval: bool,
    /// Which places are sealed.
    #[cfg(feature = "sealed")]
    pub seals: crate::sealed::Seals,
}

impl Profile {
    /// 2f + 1 holders, all online, of which f + 1 approve.
    pub fn least(f: usize) -> Profile {
        let (n, fixed, flat, approval) = (2 * f + 1, true, false, false);
        Profile {
            n,
            f,
            m: n,
            t: n,
            approvers: f + 1,
            slots: 1,
            fixed,
            flat,
            approval,
            #[cfg(feature = "sealed")]
            seals: crate::sealed::Seals::None,
        }
    }

    /// 3f + 1 holders on f + 1 slots, all online, of which f + 1 approve in a round of their own.
    pub fn packed(f: usize) -> Profile {
        let (n, fixed, flat, approval) = (3 * f + 1, true, true, true);
        Profile {
            n,
            f,
            m: n,
            t: n,
            approvers: f + 1,
            slots: f + 1,
            fixed,
            flat,
            approval,
            #[cfg(feature = "sealed")]
            seals: crate::sealed::Seals::None,
        }
    }

    fn sizes(&self) -> bool {
        let (n, f, m, t) = (self.n, self.f, self.m, self.t);
        f >= 1 && f <= 12 && 2 * f < t && t <= m && m <= n && n <= 31
    }

    fn online(&self) -> bool {
        let (f, m, t) = (self.f, self.m, self.t);
        f < self.approvers && self.approvers <= t && (self.fixed || (t < m && 2 * t > m + f))
    }

    fn forms(&self) -> bool {
        (!self.flat || self.t > 3 * self.f) && (!self.approval || self.fixed)
    }

    fn packs(&self) -> bool {
        let all = self.n == self.t && self.flat && self.approval;
        #[cfg(feature = "sealed")]
        let all = all || (self.n == self.t && self.flat && self.fixed && self.sealed());
        self.slots == 1 || (self.slots >= 1 && self.slots <= self.f + 1 && all)
    }

    /// Whether the profile is admitted.
    pub fn valid(&self) -> bool {
        #[cfg(feature = "sealed")]
        if !self.seals_fit() {
            return false;
        }
        self.sizes() && self.online() && self.forms() && self.packs() && Code::of(self.f, self.m).is_some()
    }

    /// Its eight bytes.
    pub fn encode(&self) -> [u8; 8] {
        let flags = self.fixed as u8 | (self.flat as u8) << 1 | (self.approval as u8) << 2;
        #[cfg(feature = "sealed")]
        let flags = flags | (self.seals as u8) << 3;
        let (n, f, m, t) = (self.n as u8, self.f as u8, self.m as u8, self.t as u8);
        [n, f, m, t, self.approvers as u8, self.slots as u8, flags, VERSION]
    }

    /// From its bytes.
    pub fn decode(b: &[u8]) -> Result<Profile, Abort> {
        if b.len() != 8 {
            return Err(Abort::Malformed);
        }
        let (n, f, m, t) = (b[0] as usize, b[1] as usize, b[2] as usize, b[3] as usize);
        let (fixed, flat, approval) = (b[6] & 1 == 1, b[6] & 2 == 2, b[6] & 4 == 4);
        let (approvers, slots) = (b[4] as usize, b[5] as usize);
        let p = Profile {
            n,
            f,
            m,
            t,
            approvers,
            slots,
            fixed,
            flat,
            approval,
            #[cfg(feature = "sealed")]
            seals: crate::sealed::Seals::of(b[6] >> 3),
        };
        if p.valid() && p.encode() == b { Ok(p) } else { Err(Abort::Order) }
    }

    /// Whether a set-up has this count of holders, degree and slots.
    pub fn fits(&self, terms: &Terms) -> bool {
        terms.valid() && terms.n == self.n && terms.f == self.f && terms.slots == self.slots
    }

    /// The code of batches. It panics if f has no code, and does not test the rest of the profile.
    pub fn code(&self) -> Code {
        match Code::of(self.f, self.m) {
            Some(code) => code,
            None => panic!("the profile is not valid"),
        }
    }

    /// R, the greatest value of a gate.
    pub fn gate_range(&self) -> u32 {
        (self.f as u32 + 1) * ((1 << GATE_BITS) - 1)
    }

    /// The slot of the engine in which slot j of the test holds its residues modulo p, for the item with this index.
    pub fn short_slot(&self, index: usize, j: usize) -> usize {
        (index + j) % self.slots
    }

    /// The first place and the count of the places whose high bits lie in slot s of the engine.
    pub fn top(&self, s: usize) -> (usize, usize) {
        let each = LOW.div_ceil(self.slots);
        (each * s, if each * (s + 1) <= LOW { each } else { LOW - each * s })
    }

    /// The slot of the bits of item i among count new items of one kind.
    pub fn bit_slot(&self, i: usize, count: usize) -> usize {
        i / count.div_ceil(self.slots)
    }
}

/// The count members of a set from rank turn on, in a circle.
pub fn in_turn(set: Set, turn: usize, count: usize) -> Vec<usize> {
    let (all, mut out) = (members(set), Vec::with_capacity(count));
    for i in 0..count {
        out.push(all[(turn + i) % all.len()]);
    }
    out
}

/// The set of these members.
pub fn panel(set: Set, turn: usize, count: usize) -> Set {
    let (list, mut out) = (in_turn(set, turn, count), 0);
    for i in 0..list.len() {
        out |= 1 << list[i];
    }
    out
}
