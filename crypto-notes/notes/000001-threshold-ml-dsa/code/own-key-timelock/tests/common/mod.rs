//! A committee with its announcements for one view.
#![allow(dead_code)]
use harness::seed::Seeds;
use own_key_timelock::*;

pub const SALT: [u8; 32] = [9; 32];

pub struct View {
    pub epoch: Epoch,
    pub view: u64,
    pub releases: Vec<[u8; 32]>,
    pub announced: Vec<Option<Entry>>,
}

impl View {
    pub fn new(seeds: Seeds, rule: Rule, n: usize, view: u64, unkeyed: &[usize]) -> View {
        let epoch = Epoch { chain: [1; 32], number: 2, committee: [3; 64], n, rule };
        let cx = epoch.context(view);
        let releases: Vec<_> = (0..n).map(|j| release(&seeds.get("root", j, 0), &cx, j)).collect();
        let entry = |j: usize| Entry {
            key: key_of(&cx, &SALT, j, &releases[j]),
            digest: digest_of(&cx, j, &releases[j]),
        };
        let announced = (0..n).map(|j| (!unkeyed.contains(&j)).then(|| entry(j))).collect();
        View { epoch, view, releases, announced }
    }

    pub fn table(&self) -> Option<Table> {
        Table::for_rule(&self.epoch, self.view, &SALT, &self.announced)
    }

    /// The fields of the votes of these parties.
    pub fn votes(&self, table: &Table, parties: &[usize]) -> Vec<Option<[u8; 32]>> {
        (0..self.releases.len())
            .map(|j| if parties.contains(&j) { table.field(j, &self.releases[j]) } else { None })
            .collect()
    }
}
