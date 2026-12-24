//! The keys of the groups that hold one signer.
use crate::Abort;
use pingo::hash::Seed;
use pingo::memory::space;
use pingo::params::choose;
use zeroize::Zeroize;

/// The seed of each group of 1 to a + 1 signers that holds this one. A group is a set of places, one bit for each.
pub struct Groups {
    /// The signer set, by place.
    pub set: Vec<usize>,
    /// This signer's place.
    pub me: usize,
    /// The most receivers on a key.
    pub a: usize,
    /// The groups, as rising numbers.
    groups: Vec<u32>,
    seeds: Vec<Seed>,
}

impl Drop for Groups {
    fn drop(&mut self) {
        self.seeds.zeroize();
    }
}

/// The count of groups of 1 to a + 1 among t places that hold one place, for a below t.
fn count(t: usize, a: usize) -> usize {
    let mut out = 0;
    for others in 0..a + 1 {
        out += choose(t - 1, others);
    }
    out
}

/// All groups of 1 to a + 1 among t places that hold the place me, as rising numbers.
pub fn list(t: usize, a: usize, me: usize) -> Result<Vec<u32>, Abort> {
    let mut out = space(count(t, a))?;
    out.push(1u32 << me);
    let mut from = 0;
    for _ in 0..a {
        let to = out.len();
        for i in from..to {
            let others = out[i] ^ (1 << me);
            for p in (32 - others.leading_zeros()) as usize..t {
                if p != me {
                    out.push(out[i] | (1 << p));
                }
            }
        }
        from = to;
    }
    out.sort_unstable();
    Ok(out)
}

impl Groups {
    /// From the seeds in the order of list.
    pub fn new(set: &[usize], me: usize, a: usize, seeds: Vec<Seed>) -> Result<Groups, Abort> {
        let mut out = Groups { set: set.to_vec(), me, a, groups: Vec::new(), seeds };
        if set.len() > 31 || me >= set.len() || a == 0 || a >= set.len() {
            return Err(Abort::Refused);
        }
        out.groups = list(set.len(), a, me)?;
        if out.groups.len() == out.seeds.len() { Ok(out) } else { Err(Abort::Refused) }
    }

    /// T.
    pub fn t(&self) -> usize {
        self.set.len()
    }

    /// The seed of a group that holds this signer and has at most a + 1 members. It panics on another.
    pub fn seed(&self, group: u32) -> &Seed {
        let (mut low, mut high) = (0, self.groups.len());
        while high - low > 1 {
            let middle = (low + high) / 2;
            if self.groups[middle] <= group { low = middle } else { high = middle }
        }
        assert!(self.groups[low] == group);
        &self.seeds[low]
    }

    /// The parties of a group, one bit for each, as streams name them.
    pub fn parties(&self, group: u32) -> u64 {
        let mut out = 0;
        for p in 0..self.set.len() {
            out |= (((group >> p) & 1) as u64) << self.set[p];
        }
        out
    }

    /// The key of the pair with the place l and the pair as parties. At the own place it is the own seed.
    pub fn pair(&self, l: usize) -> (&Seed, u64) {
        let group = (1 << self.me) | (1 << l);
        (self.seed(group), self.parties(group))
    }

    /// Keys from a dealer, for tests: each seed hashes a root and the group.
    #[cfg(any(test, feature = "dealer"))]
    pub fn dealt(t: usize, me: usize, a: usize, root: &[u8]) -> Groups {
        let seed = |g: &u32| pingo::hash::bytes("pingo/test-group", &[root, &g.to_le_bytes()]);
        let set: Vec<usize> = (0..t).collect();
        Groups::new(&set, me, a, list(t, a, me).expect("a list").iter().map(seed).collect()).expect("groups")
    }
}
