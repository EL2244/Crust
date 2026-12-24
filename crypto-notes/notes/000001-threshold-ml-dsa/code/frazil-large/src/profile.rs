//! Profiles: the constants of a key.
use large_engine::keys::Keys;
use large_engine::points::Terms;

/// Places of the wide part, which faces s_1, and of the narrow part, which faces s_2.
pub const PLACES: [usize; 2] = [1280, 1536];
/// Places of both.
pub const BOTH: usize = 2816;
/// Coefficients of Gamma that are held.
pub const GAMMA: usize = 128;
/// The cells G.
pub const CELLS: usize = 128;
/// k_0.
pub const AHEAD: usize = 4;
/// The scales of x_1 and of 2 x_2 in Commit.
pub const SCALES: [u64; 2] = [516, 43];
/// g', the integer nearest to 2^64 / 2 k_1 q.
pub const FACTOR: u64 = 2_132_919_163;
/// 2^64 times the level with its margin over the circle, rounded up.
pub const LEVEL: u64 = 6_588_621_948_905_050_795;
/// Wires over bits of an element of K.
pub const WHOLE: usize = 32;
/// Bytes of an encoded profile.
pub const PROFILE_BYTES: usize = 5;
/// The most positions of a chain.
pub const MOST_POSITIONS: usize = 16;

/// The constants of a key, or of a batch among its preparers. All holders prepare unless absent is set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    /// The signers.
    pub t: usize,
    /// The holders, the corrupt ones and the slots.
    pub terms: Terms,
    /// The sizes T_1 and T_2 of the panels of Commit.
    pub panels: [usize; 2],
    /// The digits r_w of a term of w.
    pub digits: usize,
    /// Whether lists are chains.
    pub chain: bool,
    /// Whether batches of attempts deal on keys of three.
    pub groups: bool,
    /// Whether holders may be absent from batches.
    pub absent: bool,
    /// Whether the key serves the form with few signers, and no other.
    pub few: bool,
}

impl Profile {
    /// The profile for t signers among n holders beside f corrupt ones, if there is one.
    pub fn row(t: usize, n: usize, f: usize) -> Option<Profile> {
        let (panels, digits) = match (t, n, f) {
            (5, 7, 2) => ([4, 5], 12),
            (9, 13, 4) => ([7, 9], 12),
            (17, 25, 8) => ([13, 19], 12),
            (34, 50, 16) => ([25, 36], 13),
            (67, 100, 33) => ([50, 68], 13),
            _ => return None,
        };
        Some(Profile {
            t,
            terms: Terms::most(n, f),
            panels,
            digits,
            chain: false,
            groups: false,
            absent: false,
            few: false,
        })
    }

    /// The profile for t > f signers among the holders of a row, for the form with few signers.
    pub fn few(t: usize, n: usize, f: usize) -> Option<Profile> {
        let row = Profile::row(2 * f + 1 + (n == 50) as usize, n, f)?;
        if t > f && t <= n { Some(Profile { t, absent: true, few: true, ..row }) } else { None }
    }

    /// The same row with chains.
    pub fn chained(self) -> Profile {
        Profile { chain: true, ..self }
    }

    /// The same row on keys of three.
    pub fn on_groups(self) -> Profile {
        Profile { groups: true, ..self }
    }

    /// The same row with absent holders.
    pub fn with_absent(self) -> Profile {
        Profile { absent: true, ..self }
    }

    /// The profile of a batch among these holders, rising, on this many slots, with ranks for numbers. None unless the
    /// terms are valid and, but for few signers, T or more prepare.
    pub fn among(&self, members: &[usize], slots: usize) -> Option<Profile> {
        let (m, terms) = (members.len(), self.terms.among(members, slots));
        let panels = [self.panels[0].min(m), self.panels[1].min(m)];
        if (m >= self.t || self.few) && terms.valid() {
            Some(Profile { terms, panels, ..*self })
        } else {
            None
        }
    }

    /// All holders, on the wires of a batch with this many slots.
    pub fn on(&self, slots: usize) -> Profile {
        let mut all = Vec::with_capacity(self.terms.n);
        for j in 0..self.terms.n {
            all.push(j);
        }
        if slots == self.terms.slots {
            *self
        } else {
            Profile { terms: self.terms.among(&all, slots), ..*self }
        }
    }

    /// The rank of a holder among the preparers.
    pub fn rank(&self, number: usize) -> Option<usize> {
        let mut out = None;
        for i in 0..self.terms.n {
            if out.is_none() && self.terms.number(i) == number {
                out = Some(i);
            }
        }
        out
    }

    /// Whether all these holders prepare.
    pub fn holds(&self, numbers: &[usize]) -> bool {
        let mut out = true;
        for i in 0..numbers.len() {
            out &= self.rank(numbers[i]).is_some();
        }
        out
    }

    /// The numbers of the preparers.
    pub fn members(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.terms.n);
        for i in 0..self.terms.n {
            out.push(self.terms.number(i));
        }
        out
    }

    /// Whether the profile is one of the table, or one that few gives for the form with few signers.
    pub fn valid(&self) -> bool {
        if self.few {
            return Profile::few(self.t, self.terms.n, self.terms.f)
                == Some(Profile { chain: false, groups: false, ..*self });
        }
        Profile::row(self.t, self.terms.n, self.terms.f)
            == Some(Profile { chain: false, groups: false, absent: false, ..*self })
    }

    /// T, N, f, the forms of lists and of keys, and the version of the specification.
    pub fn encode(&self) -> [u8; PROFILE_BYTES] {
        let form = self.chain as u8 + 2 * self.groups as u8 + 4 * self.absent as u8 + 8 * self.few as u8;
        [self.t as u8, self.terms.n as u8, self.terms.f as u8, form, 1]
    }

    /// From these bytes.
    pub fn decode(b: &[u8]) -> Option<Profile> {
        if b.len() != PROFILE_BYTES || b[3] > 15 || b[3] >> 2 == 2 || b[4] != 1 {
            return None;
        }
        if b[3] > 7 {
            let row = Profile::few(b[0] as usize, b[1] as usize, b[2] as usize)?;
            return Some(Profile { chain: b[3] & 1 == 1, groups: b[3] & 2 == 2, ..row });
        }
        let row = Profile::row(b[0] as usize, b[1] as usize, b[2] as usize)?;
        Some(Profile { chain: b[3] & 1 == 1, groups: b[3] & 2 == 2, absent: b[3] > 3, ..row })
    }

    /// Whether keys have the terms and the form of the profile.
    pub fn fits(&self, keys: &Keys) -> bool {
        keys.terms() == self.terms && keys.has_groups() == self.groups
    }

    /// The attempts or kits V that share the wires of a set.
    pub fn values(&self) -> usize {
        4 * self.terms.slots
    }

    /// kappa_z, the greatest power of two among the slots.
    pub fn turns(&self) -> usize {
        1 << self.terms.slots.ilog2()
    }

    /// The bundles of a vector of 1,280 residues.
    pub fn bundles(&self) -> usize {
        PLACES[0] / self.turns()
    }

    /// The places of piece k of a part, among N pieces.
    pub fn piece(&self, part: usize, k: usize) -> (usize, usize) {
        (PLACES[part] * k / self.terms.n, PLACES[part] * (k + 1) / self.terms.n)
    }

    /// Whether holder j lies in the panel of a part that starts at holder first.
    pub fn sends(&self, part: usize, first: usize, j: usize) -> bool {
        (j + self.terms.n - first % self.terms.n) % self.terms.n < self.panels[part]
    }

    /// Bytes of a set of holders.
    pub fn set_bytes(&self) -> usize {
        self.terms.n.div_ceil(8)
    }

    /// A set of holders, one bit for each.
    pub fn put_set(&self, members: &[usize]) -> Vec<u8> {
        let mut out = vec![0; self.set_bytes()];
        for i in 0..members.len() {
            out[members[i] / 8 % self.set_bytes()] |= 1 << (members[i] % 8);
        }
        out
    }

    /// The numbers that these bytes name, rising.
    pub fn take_set(b: &[u8]) -> Vec<usize> {
        let mut out = Vec::new();
        for j in 0..8 * b.len() {
            if (b[j / 8] >> (j % 8)) & 1 == 1 {
                out.push(j);
            }
        }
        out
    }

    /// The members of a set, rising. None unless they are T holders.
    pub fn signers(&self, b: &[u8]) -> Option<Vec<usize>> {
        let out = Profile::take_set(b);
        let good = b.len() == self.set_bytes() && out.len() == self.t && out[self.t - 1] < self.terms.n;
        if good { Some(out) } else { None }
    }
}

/// The index j_0 of the verdict bit for a public D.
pub fn first_cell(d: u64) -> usize {
    ((d as u128 + LEVEL as u128).div_ceil(1 << 57) % CELLS as u128) as usize
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_meet_the_conditions_of_the_proof() {
        for (t, n, f) in [(5, 7, 2), (9, 13, 4), (17, 25, 8), (34, 50, 16), (67, 100, 33)] {
            let p = Profile::row(t, n, f).unwrap();
            assert!(p.terms.valid() && t > 2 * f && t > p.terms.degree() && 2 * t - n > f);
            assert!(p.panels.iter().all(|x| *x > p.terms.degree() && *x <= n && x - f <= 140));
            assert_eq!(Profile::decode(&p.encode()), Some(p));
        }
        let q = mldsa::Q as u128;
        assert_eq!(FACTOR as u128, ((1 << 64) + 516 * q) / (1032 * q));
    }
}
