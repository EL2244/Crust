//! What a holder of a key for dealt masks derives from its store. All holders sign, and each has one rest, its piece.
use super::Group;
use super::Store;
use super::Turn;
use super::seed_of;
use crate::Abort;
use crate::STACK;
use crate::dealt::groups;
use crate::dealt::groups::Groups;
use crate::pieces::Held;
use glaze::steer;
use mldsa::keccak::Xof;
use pingo::hash::Seed;
use pingo::memory::Wiped;
use pingo::memory::space;
use pingo::params::Q;
use pingo::ramp;
use std::sync::Arc;
use zeroize::Zeroizing;

/// The tables of steering as a key holds them. Their padding keeps old bytes of the stack, so the whole box is wiped.
type Tables = Wiped<steer::Table>;

/// What one signer holds. It comes from Store::dealt_key.
pub struct Key {
    pub(crate) group: Arc<Group>,
    pub(crate) steering: Tables,
    pub(crate) groups: Groups,
    pub(crate) turn: Box<Turn>,
}

impl Key {
    /// The group.
    pub fn group(&self) -> &Arc<Group> {
        &self.group
    }

    /// This signer's number, which is its place.
    pub fn party(&self) -> usize {
        self.groups.me
    }

    /// The keys of its groups, which a cheater knows.
    #[cfg(feature = "dealer")]
    pub fn groups(&self) -> &Groups {
        &self.groups
    }
}

/// The tables of steering for the cells of the row.
pub(crate) fn steering(g: &Group) -> steer::Table {
    steer::Table::new(&g.public, g.d.row.dev2, (Q - 1) >> g.plan.row().cell)
}

/// The place of a group in a rising list that holds it.
fn index(list: &[u32], group: u32) -> usize {
    let (mut low, mut high) = (0, list.len());
    while high - low > 1 {
        let middle = (low + high) / 2;
        if list[middle] <= group { low = middle } else { high = middle }
    }
    low
}

/// Adds a seed to the root of each group that holds this party and lies among the holders of the seed.
fn spread(seed: &[u8], others: u32, me: u32, list: &[u32], roots: &mut [Xof]) {
    let mut some = others;
    while some != 0 {
        roots[index(list, some | me)].absorb(seed);
        some = (some - 1) & others;
    }
    roots[index(list, me)].absorb(seed);
}

impl Store {
    /// The seed of each group of 1 to a + 1 holders that holds this one, in one pass over the seeds.
    fn group_seeds(&self, list: &[u32]) -> Result<Vec<Seed>, Abort> {
        let (g, me, mut roots) = (&self.group, 1u32 << self.party, emptied!(space(list.len())?));
        for m in 0..list.len() {
            roots.push(ramp::root(&g.sid, list[m] as u64));
        }
        for m in 0..self.held.len() {
            spread(&self.seeds[32 * m..32 * m + 32], self.held[m] as u32 ^ me, me, list, &mut roots);
        }
        let mut out = space(list.len())?;
        for m in 0..list.len() {
            let root = Zeroizing::new(roots[m].clone().digest64());
            out.push(seed_of(&g.kid, list[m] as u64, &root));
        }
        Ok(out)
    }

    /// All that the party needs to take part in pools on dealt masks. A key of another form is refused.
    pub fn dealt_key(&self) -> Result<Key, Abort> {
        ct::wiped!(STACK, {
            let g = &self.group;
            if !g.plan.row().dealt {
                return Err(Abort::Refused);
            }
            let held = Held { sid: &g.sid, salt: &g.salt, groups: &self.held, seeds: &self.seeds };
            let drawn = g.laws.draw(&g.plan, held, self.party, &[g.plan.all()])?;
            if !drawn.good {
                return Err(Abort::Own);
            }
            let turn = Box::new(Turn::new(g, &drawn.shares[0].0, &drawn.shares[0].1)?);
            let (n, a, mut set) = (g.d.row.n, g.plan.receivers(), Vec::new());
            for p in 0..n {
                set.push(p);
            }
            let seeds = self.group_seeds(&groups::list(n, a, self.party)?)?;
            let groups = Groups::new(&set, self.party, a, seeds)?;
            Ok(Key { group: g.clone(), steering: Tables::new(steering(g)), groups, turn })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rows::{Plan, find_dealt};
    use pingo::params::K;

    #[test]
    fn a_failed_draw_refuses_the_key() {
        for spoil in 0..2 {
            let mut p = Plan::dealt(&find_dealt(5, 11).unwrap(), 3, 1).unwrap();
            p.spoil = spoil;
            let record = pingo::key::record([&[1; 64]; 4], &[2; 32], &[0; ramp::SIZE], &[[0; 256]; K]);
            let group = Arc::new(Group::read(&p, &[1; 64], &record).unwrap());
            let store = Store::new(group, 0, vec![7; 32 * 4]).unwrap();
            assert_eq!(store.dealt_key().err(), (spoil > 0).then_some(Abort::Own));
        }
    }

    #[test]
    fn a_piece_that_fails_the_key_check_refuses_the_key() {
        for less in [0, 100] {
            let mut p = Plan::dealt(&find_dealt(5, 11).unwrap(), 3, 1).unwrap();
            p.row_mut().base.b -= less;
            let record = pingo::key::record([&[1; 64]; 4], &[2; 32], &[0; ramp::SIZE], &[[0; 256]; K]);
            let group = Arc::new(Group::read(&p, &[1; 64], &record).unwrap());
            let store = Store::new(group, 0, vec![7; 32 * 4]).unwrap();
            assert_eq!(store.dealt_key().err(), (less > 0).then_some(Abort::Own));
        }
    }
}
