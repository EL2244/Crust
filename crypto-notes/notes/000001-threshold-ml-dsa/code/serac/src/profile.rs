//! Profiles: the constants of a key.
use nunatak_cores::profile::Profile as Cores;
use nunatak_cores::profile::Roles;
use seed_engine::Set;
use seed_engine::keys::Terms;
use seed_engine::program::members;

/// Places of a nonce.
pub const NONCE: usize = 1280;
/// Places of a core.
pub const CORE: usize = 1536;
/// The version of all rules, tables, constants and labels, those of other crates too. A change takes a new version and new keys.
pub const VERSION: u8 = 1;
/// The most attempts of a batch.
pub const MOST_ATTEMPTS: usize = 128;
// Labels take the index of an attempt in one byte.
const _: () = assert!(MOST_ATTEMPTS <= 256);

/// The two kinds of keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// f + 1 sign. All open each block, Check runs by tags, and helpers deposit for the release.
    First,
    /// 2f + 1 sign. Runs of signers open the blocks, and the release stands for Check.
    Second,
}

/// The constants of a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    /// The kind.
    pub kind: Kind,
    /// The signers.
    pub t: usize,
    /// The scale k: 320, 384 or 480.
    pub scale: usize,
    /// Holders, degree, slots, stages and the constants of cores, as for the coarse form of Nunatak on cores.
    pub cores: Cores,
    /// Whether the key has the sealed form.
    #[cfg(feature = "sealed")]
    pub sealed: bool,
}

/// A block of a stage: its first place in the stage, its places, and its openers.
pub type Part = (usize, usize, Set);

/// The signers number b to b + t / 2, modulo t.
fn openers(all: &[usize], b: usize, t: usize) -> Set {
    let mut out = 0;
    for i in 0..t / 2 + 1 {
        out |= 1 << all[(b + i) % t];
    }
    out
}

impl Profile {
    /// The row for t signers among n holders with degree f, if there is one.
    pub fn row(t: usize, n: usize, f: usize, stages: usize) -> Option<Profile> {
        let [slots, block_digits, cell_bits, kept, scale] = match (t, n, f) {
            (2 | 3, 3, 1) | (3, 5, 2) => [1, 18, 10, 9, 480],
            (5, 5, 2) => [1, 18, 10, 10, 480],
            (5, 9, 4) => [1, 18, 10, 10, 384],
            (3, 4, 1) => [2, 18, 10, 9, 480],
            (5, 7, 2) => [3, 18, 10, 10, 480],
            (7, 10, 3) => [4, 18, 10, 10, 480],
            (9, 13, 4) => [5, 18, 10, 10, 480],
            (17, 25, 8) => [9, 19, 11, 10, 480],
            _ => return None,
        };
        if !(1..=3).contains(&stages) {
            return None;
        }
        let cores = Cores::cores(n, f, stages, [block_digits, kept - 4, cell_bits, slots]);
        Some(Profile {
            kind: if t == f + 1 { Kind::First } else { Kind::Second },
            t,
            scale,
            cores,
            #[cfg(feature = "sealed")]
            sealed: false,
        })
    }

    /// Whether the profile is a row.
    pub fn valid(&self) -> bool {
        #[cfg(feature = "sealed")]
        if self.sealed {
            return Profile { sealed: false, ..*self }.valid();
        }
        Profile::row(self.t, self.cores.n, self.cores.f, self.cores.stages) == Some(*self)
    }

    /// The five bytes that name a row and the version.
    pub fn encode(&self) -> [u8; 5] {
        #[cfg(feature = "sealed")]
        if self.sealed {
            let [t, n, f, stages, version] = Profile { sealed: false, ..*self }.encode();
            return [t, n, f, stages, version | crate::sealed::FLAG];
        }
        [self.t as u8, self.cores.n as u8, self.cores.f as u8, self.cores.stages as u8, VERSION]
    }

    /// Whether a set-up has the count of holders, the degree and the slots of the profile.
    pub fn fits(&self, terms: &Terms) -> bool {
        self.cores.sized(terms)
    }

    /// The roles of a batch: the helpers, and then the signers from number turn on, in a cycle. None unless t signers
    /// lie among the preparers, which are all holders.
    pub fn roles(&self, signers: Set, preparers: Set, turn: usize) -> Option<Roles> {
        let sizes = signers.count_ones() as usize == self.t && preparers == (1 << self.cores.n) - 1;
        if !sizes || signers & !preparers != 0 || turn >= self.t {
            return None;
        }
        let (mut order, all) = (members(preparers & !signers), members(signers));
        order.extend_from_slice(&all[turn..]);
        order.extend_from_slice(&all[..turn]);
        Some(Roles { signers, preparers, order })
    }

    /// The signers that deal in a batch of attempts.
    pub fn dealing(&self) -> usize {
        let (chain, helpers) = (self.cores.chain(), self.cores.n - self.t);
        (chain.summands - (chain.lines.len() == 1) as usize).max(helpers) - helpers
    }

    /// The blocks of a stage.
    pub fn parts(&self, signers: Set) -> Vec<Part> {
        let (n, t, all) = (self.cores.block(), self.t, members(signers));
        if self.kind == Kind::First {
            return vec![(0, n, signers)];
        }
        let mut out = Vec::with_capacity(t);
        for b in 0..t {
            out.push((b * n / t, (b + 1) * n / t - b * n / t, openers(&all, b, t)));
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The rank modulo q of the columns outside a set.
    fn rank(rows: &[Vec<i32>], without: Set) -> usize {
        let (q, mut base) = (mldsa::Q as i64, Vec::<(usize, Vec<i64>)>::new());
        for row in rows {
            let mut x: Vec<i64> =
                (0..row.len()).map(|i| row[i] as i64 * (1 - (without >> i & 1)) as i64).collect();
            for (at, other) in &base {
                let (a, b) = (x[*at], other[*at]);
                x.iter_mut().zip(other).for_each(|(v, w)| *v = (*v * b - w * a).rem_euclid(q));
            }
            base.extend(x.iter().position(|v| *v != 0).map(|at| (at, x)));
        }
        base.len()
    }

    #[test]
    fn the_rows_are_those_of_the_specification() {
        let mut rows = Vec::new();
        for i in 0..1 << 15 {
            if let Some(p) = Profile::row(i >> 10, i >> 5 & 31, i & 31, 2) {
                let (c, chain) = (p.cores, p.cores.chain());
                let lines = (chain.lines.len(), chain.summands - (chain.lines.len() == 1) as usize);
                let cells = [c.block_digits, c.cell_bits, c.middle + 4];
                rows.push((p.encode(), p.kind == Kind::First, c.slots, cells, p.scale, lines));
            }
        }
        let want = [
            ([2, 3, 1, 2, 1], true, 1, [18, 10, 9], 480, (1, 1)),
            ([3, 3, 1, 2, 1], false, 1, [18, 10, 9], 480, (1, 1)),
            ([3, 4, 1, 2, 1], false, 2, [18, 10, 9], 480, (1, 1)),
            ([3, 5, 2, 2, 1], true, 1, [18, 10, 9], 480, (1, 2)),
            ([5, 5, 2, 2, 1], false, 1, [18, 10, 10], 480, (1, 2)),
            ([5, 7, 2, 2, 1], false, 3, [18, 10, 10], 480, (1, 2)),
            ([5, 9, 4, 2, 1], true, 1, [18, 10, 10], 384, (3, 9)),
            ([7, 10, 3, 2, 1], false, 4, [18, 10, 10], 480, (2, 6)),
            ([9, 13, 4, 2, 1], false, 5, [18, 10, 10], 480, (3, 9)),
            ([17, 25, 8, 2, 1], false, 9, [19, 11, 10], 480, (5, 20)),
        ];
        assert_eq!(rows, want);
        assert!([0, 4].iter().all(|&s| Profile::row(3, 4, 1, s).is_none()));
    }

    #[test]
    fn chains_keep_their_rank_and_blocks_their_openers() {
        for (t, n, f) in [(3, 3, 1), (5, 5, 2), (5, 9, 4), (5, 7, 2), (7, 10, 3), (9, 13, 4), (17, 25, 8)] {
            let (p, signers) = (Profile::row(t, n, f, 2).unwrap(), (1 << t) - 1);
            let (chain, parts) = (p.cores.chain(), p.parts(signers));
            let rows = chain.matrix().0;
            let sets = |size| seed_engine::keys::sets(chain.summands, size, 0);
            assert!(chain.summands <= n && sets(f).iter().all(|c| rank(&rows, *c) == rows.len()));
            assert!(sets(f + 1).iter().any(|c| rank(&rows, *c) < rows.len()));
            assert!(
                parts.iter().all(|x| x.2.count_ones() as usize > f)
                    && parts.iter().map(|x| x.1).sum::<usize>() == 768
            );
            for pair in seed_engine::keys::sets(t, 2, 0) {
                assert!(parts.iter().any(|x| x.2 & pair == pair));
            }
            assert!(
                (0..t).all(
                    |j| parts.iter().filter(|x| x.2 >> j & 1 == 1).map(|x| 2 * x.1).sum::<usize>() >= 768
                )
            );
        }
    }
}
