//! Profiles, and the rules that name makers, keepers and senders.
use frazil::profile::Form;
use frazil::profile::Profile as Inner;
use seed_engine::Set;
use seed_engine::keys::Long;
use seed_engine::keys::Terms;

/// The most holders.
pub const MOST_HOLDERS: usize = 64;
/// Bytes of a profile.
pub const PROFILE_BYTES: usize = 5;
/// The longest list.
pub const LONGEST: usize = 16;

/// A set of holders, with bit i for holder i.
pub type Holders = u64;

/// The constants of a key. Helpers have the numbers 0 to M - 1 among all parties, and holder i has M + i.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    /// The helpers.
    pub m: usize,
    /// The most corrupt helpers.
    pub h: usize,
    /// The holders.
    pub n: usize,
    /// The signers.
    pub t: usize,
    /// The profile of Frazil in three rounds among the helpers.
    pub inner: Inner,
    /// The sizes T_1 and T_2 of the lists of makers.
    pub makers: [usize; 2],
    /// The digits r_w of a term of w.
    pub digits: usize,
}

/// The set of a list of helpers.
pub fn set(list: &[usize]) -> Set {
    let mut out = 0;
    for i in 0..list.len() {
        out |= 1 << list[i];
    }
    out
}

impl Profile {
    /// The profile for m helpers with degree h and t signers among n holders, if there is one.
    pub fn row(m: usize, h: usize, n: usize, t: usize) -> Option<Profile> {
        let [a, b, digits] = match (m, h) {
            (3, 1) | (4, 1) => [2, 3, 11],
            (5, 2) => [3, 5, 12],
            (7, 2) => [3, 4, 11],
            (10, 3) => [5, 6, 11],
            (13, 4) => [6, 9, 11],
            (13, 6) | (19, 6) => [9, 13, 12],
            (17, 8) => [12, 17, 13],
            (25, 8) => [11, 17, 12],
            _ => return None,
        };
        let inner = Inner::row(Form::Three, 2 * h + 1, m, h)?;
        if 2 <= t && t <= n && n <= MOST_HOLDERS {
            Some(Profile { m, h, n, t, inner, makers: [a, b], digits })
        } else {
            None
        }
    }

    /// Whether the profile is one of the table.
    pub fn valid(&self) -> bool {
        Profile::row(self.m, self.h, self.n, self.t) == Some(*self)
    }

    /// Whether a set-up fits the helpers, on one of the first two forms of streams.
    pub fn fits(&self, terms: &Terms) -> bool {
        (terms.long == Long::Aes || terms.long == Long::Keccak) && self.inner.fits(terms)
    }

    /// M, h, N, T and the version of the specification.
    pub fn encode(&self) -> [u8; PROFILE_BYTES] {
        [self.m as u8, self.h as u8, self.n as u8, self.t as u8, 1]
    }

    /// From these bytes.
    pub fn decode(b: &[u8]) -> Option<Profile> {
        if b.len() != PROFILE_BYTES || b[4] != 1 {
            return None;
        }
        Profile::row(b[0] as usize, b[1] as usize, b[2] as usize, b[3] as usize)
    }

    /// Helpers and holders.
    pub fn parties(&self) -> usize {
        self.m + self.n
    }

    /// The slots, which are M - 2h.
    pub fn slots(&self) -> usize {
        self.inner.slots
    }

    /// The keepers of an attempt or a coin.
    pub fn keepers(&self) -> usize {
        self.h + 1
    }

    /// The rows that hold 256 coefficients.
    pub fn rows(&self) -> usize {
        256usize.div_ceil(self.slots())
    }

    /// The wires of a kit modulo P and in K.
    pub fn wires(&self) -> [usize; 2] {
        [5 + 8 * self.keepers(), 1 + 2 * self.keepers()]
    }

    /// Its products.
    pub fn products(&self) -> [usize; 2] {
        [4 + 6 * self.keepers(), 2 * self.keepers() + self.inner.cells()]
    }

    /// Helpers in a circle, from number first on.
    pub fn arc(&self, first: usize, count: usize) -> Vec<usize> {
        let mut out = Vec::with_capacity(count);
        for i in 0..count {
            out.push((first + i) % self.m);
        }
        out
    }

    /// The list R_2 of an attempt. R_1 and the keepers are its first members.
    pub fn makers_of(&self, turn: usize, attempt: usize) -> Vec<usize> {
        self.arc(turn + attempt, self.makers[1])
    }

    /// The keepers of an attempt or a coin, by place.
    pub fn keepers_of(&self, turn: usize, index: usize) -> Vec<usize> {
        self.arc(turn + index, self.keepers())
    }

    /// The senders of the wires of an attempt or a bundle of kits. All helpers send products.
    pub fn senders(&self, turn: usize, index: usize) -> Vec<usize> {
        self.arc(turn + index + self.keepers(), self.m - self.h)
    }

    /// The 2h + 1 senders of an enrolment. The first h + 1 send the wires.
    pub fn enrollers(&self, signers: Holders) -> Vec<usize> {
        self.arc((signers % self.m as u64) as usize, 2 * self.h + 1)
    }

    /// Whether these are T holders.
    pub fn admits(&self, signers: Holders) -> bool {
        signers.count_ones() as usize == self.t && (signers as u128) >> self.n == 0
    }

    /// The numbers of these holders among all parties.
    pub fn numbers(&self, signers: Holders) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.t);
        for i in 0..self.n {
            if (signers >> i) & 1 == 1 {
                out.push(self.m + i);
            }
        }
        out
    }
}
