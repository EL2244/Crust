//! Families of sets in place of all sets of f holders (specs/moulin-on-coverings.md, section 1).
use crate::Set;
use crate::hash;
use crate::hash::Digest;
use crate::keys;
use crate::keys::MOST_SEEDS;
use crate::keys::Terms;
use crate::program::members;

/// The most holders, so that a test on all sets has room.
pub const MOST: usize = 26;

/// A family in which each set of f holders lies in a member.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Family {
    n: usize,
    f: usize,
    /// The greatest size of a member.
    size: usize,
    /// The signers of a family of the second kind, or none.
    signers: Set,
    /// The members, rising, and in the second kind for each a set of f signers that holds its signers.
    sets: Vec<Set>,
    signed: Vec<Set>,
    digest: Digest,
}

/// The sets of f holders that lie in a member so far.
struct Covered {
    f: usize,
    bits: Vec<u64>,
    /// By size, all picks of f places.
    picks: Vec<Vec<Set>>,
    count: usize,
}

/// Doubles a table of sets by one more holder.
fn double(part: &mut [Set; 256], len: usize, holder: usize) {
    for a in 0..len {
        part[len + a] = part[a] | 1 << holder;
    }
}

/// For each byte of a pick of places, the holders at these places.
fn by_places(list: &[usize]) -> [[Set; 256]; 4] {
    let mut out = [[0; 256]; 4];
    for i in 0..list.len() {
        double(&mut out[i / 8], 1 << (i % 8), list[i]);
    }
    out
}

impl Covered {
    fn new(n: usize, f: usize) -> Covered {
        Covered { f, bits: vec![0; (1usize << n).div_ceil(64)], picks: vec![Vec::new(); n + 1], count: 0 }
    }

    fn has(&self, set: Set) -> bool {
        (self.bits[set as usize / 64] >> (set % 64)) & 1 == 1
    }

    fn add(&mut self, member: Set) {
        let list = members(member);
        if self.picks[list.len()].is_empty() && list.len() >= self.f {
            self.picks[list.len()] = keys::sets(list.len(), self.f, 0);
        }
        let table = by_places(&list);
        for i in 0..self.picks[list.len()].len() {
            let p = self.picks[list.len()][i] as usize;
            let set =
                table[0][p & 255] | table[1][(p >> 8) & 255] | table[2][(p >> 16) & 255] | table[3][p >> 24];
            self.count += !self.has(set) as usize;
            self.bits[set as usize / 64] |= 1 << (set % 64);
        }
    }
}

fn choose(n: usize, f: usize) -> usize {
    let mut out = 1u64;
    for i in 0..f as u64 {
        out = out * (n as u64 - i) / (i + 1);
    }
    out as usize
}

/// The lowest count members of a set.
fn lowest(mut set: Set, count: usize) -> Set {
    let mut out = 0;
    for _ in 0..count {
        out |= set & set.wrapping_neg();
        set &= set.wrapping_sub(1);
    }
    out
}

/// The image of a set under a map of holders.
fn image(set: Set, map: &[usize]) -> Set {
    let (list, mut out) = (members(set), 0);
    for i in 0..list.len() {
        out |= 1 << map[list[i]];
    }
    out
}

/// The greatest size d' of a member of a family for signers, among n > 2d holders at the degree d.
pub fn wide(n: usize, d: usize) -> usize {
    if n - 1 - d < 2 * d { n - 1 - d } else { 2 * d }
}

/// Whether the sets rise, and each has d members among n holders.
fn rising(n: usize, d: usize, sets: &[Set]) -> bool {
    let mut good = true;
    for i in 0..sets.len() {
        good &= sets[i] >> n == 0 && sets[i].count_ones() as usize == d;
        good &= i == 0 || sets[i - 1] < sets[i];
    }
    good
}

/// By ranks, each set of f among t signers with the helpers that the rule picks for it.
fn picked((n, t, size): (usize, usize, usize), covered: &mut Covered) -> Vec<Set> {
    let beside = if size - covered.f < n - t { size - covered.f } else { n - t };
    let (helpers, mut out) = (keys::sets(n - t, beside, 0), keys::sets(t, covered.f, 0));
    for i in 0..out.len() {
        let mix = (out[i] as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mix = (mix ^ mix >> 32).wrapping_mul(0xd6e8_feb8_6659_fd93);
        out[i] |= helpers[((mix >> 32) % helpers.len() as u64) as usize] << t;
        covered.add(out[i]);
    }
    out
}

/// Appends a member for each set of f holders that lies in none so far.
fn fill((n, t, size): (usize, usize, usize), covered: &mut Covered, all: &mut Vec<Set>) {
    let (low, high): (Set, Set) = ((1 << t) - 1, ((1 << n) - 1) ^ ((1 << t) - 1));
    let (f, every) = (covered.f, keys::sets(n, covered.f, 0));
    for i in 0..every.len() {
        if !covered.has(every[i]) {
            let set = every[i] | lowest(high & !every[i], size - f);
            let (room, more) = (size - set.count_ones() as usize, f - (set & low).count_ones() as usize);
            all.push(set | lowest(low & !set, if room < more { room } else { more }));
            covered.add(all[all.len() - 1]);
        }
    }
}

impl Family {
    fn named(mut self) -> Family {
        let mut all = vec![self.n as u8, self.f as u8, self.size as u8];
        all.extend_from_slice(&self.signers.to_le_bytes());
        all.extend_from_slice(&(self.sets.len() as u32).to_le_bytes());
        for i in 0..self.sets.len() + self.signed.len() {
            let set = if i < self.sets.len() { self.sets[i] } else { self.signed[i - self.sets.len()] };
            all.extend_from_slice(&set.to_le_bytes());
        }
        self.digest = hash::digest("seed-engine/family", &[&all]);
        self
    }

    /// A covering by sets of d holders, given as a rising list. None unless each set of f holders lies in a member.
    pub fn covering(n: usize, f: usize, d: usize, sets: &[Set]) -> Option<Family> {
        let sizes = n <= MOST && 1 <= f && f <= d && d < n && 2 * d < n;
        if !sizes || sets.len() > MOST_SEEDS || !rising(n, d, sets) {
            return None;
        }
        let mut covered = Covered::new(n, f);
        for i in 0..sets.len() {
            covered.add(sets[i]);
        }
        let (sets, signed, digest) = (sets.to_vec(), Vec::new(), [0; 64]);
        let family = Family { n, f, size: d, signers: 0, sets, signed, digest };
        if covered.count == choose(n, f) { Some(family.named()) } else { None }
    }

    /// The family for 2f + 1 to 2d signers beside a covering of degree d. The rule reads ranks: the signers come first,
    /// and then the others, the helpers.
    pub fn for_signers(n: usize, f: usize, d: usize, signers: Set) -> Option<Family> {
        let (t, sizes) = (signers.count_ones() as usize, n <= MOST && 1 <= f && f < d && d < n);
        if !sizes || 2 * d >= n || signers >> n != 0 || t <= 2 * f || t > 2 * d {
            return None;
        }
        let (size, low, mut covered) = (wide(n, d), (1 << t) - 1, Covered::new(n, f));
        let mut all = picked((n, t, size), &mut covered);
        fill((n, t, size), &mut covered, &mut all);
        let mut map = members(signers);
        map.extend_from_slice(&members(((1 << n) - 1) & !signers));
        let mut pairs = Vec::with_capacity(all.len());
        for i in 0..all.len() {
            let fill = lowest(low & !all[i], f - (all[i] & low).count_ones() as usize);
            pairs.push((image(all[i], &map), image(all[i] & low | fill, &map)));
        }
        pairs.sort_unstable();
        let (mut sets, mut signed) = (Vec::with_capacity(pairs.len()), Vec::with_capacity(pairs.len()));
        for i in 0..pairs.len() {
            sets.push(pairs[i].0);
            signed.push(pairs[i].1);
        }
        Some(Family { n, f, size, signers, sets, signed, digest: [0; 64] }.named())
    }

    /// Any rising list of sets of one size, with no test.
    #[cfg(feature = "lab")]
    pub fn untested(n: usize, f: usize, sets: &[Set]) -> Family {
        let (size, sets) = (sets[0].count_ones() as usize, sets.to_vec());
        Family { n, f, size, signers: 0, sets, signed: Vec::new(), digest: [0; 64] }.named()
    }

    /// The members.
    pub fn sets(&self) -> &[Set] {
        &self.sets
    }

    /// The bound on cheaters.
    pub fn cheaters(&self) -> usize {
        self.f
    }

    /// The greatest size of a member.
    pub fn size(&self) -> usize {
        self.size
    }

    /// The signers of a family of the second kind, or none.
    pub fn signers(&self) -> Set {
        self.signers
    }

    /// The digest that the name of a set-up hashes.
    pub fn digest(&self) -> &Digest {
        &self.digest
    }

    /// Whether it serves these terms.
    pub fn fits(&self, terms: &Terms) -> bool {
        if !terms.valid() || terms.n != self.n {
            return false;
        }
        let (d, t) = (terms.f, self.signers.count_ones() as usize);
        if t == 0 { self.size == d } else { t <= 2 * d && self.size == wide(self.n, d) }
    }

    /// The members without a holder, and in the second kind their sets of signers.
    pub(crate) fn held(&self, me: usize) -> (Vec<Set>, Vec<Set>) {
        let (mut sets, mut signed) = (Vec::new(), Vec::new());
        for i in 0..self.sets.len() {
            if (self.sets[i] >> me) & 1 == 0 {
                sets.push(self.sets[i]);
                if self.signers != 0 {
                    signed.push(self.signed[i]);
                }
            }
        }
        (sets, signed)
    }

    /// The sets that have a key for covers. A family for signers has none.
    pub(crate) fn covers(&self, terms: &Terms) -> Vec<Set> {
        if self.signers == 0 { terms.covers_beside(self.f) } else { Vec::new() }
    }
}
