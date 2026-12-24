//! Ties under both moduli, with sides in all slots.
use super::{Play, plane, terms};
use seed_engine::Abort;
use seed_engine::keys::Terms;
use seed_engine::program::{Factors, Family, Parties, Plan, Program, Ring, Tie, Wire};
use seed_engine::run::Run;

/// One vector of ties: the dealer, its sides slot by slot, and the bits, which lie in the last slot.
pub struct Dealt {
    pub owner: usize,
    pub sides: Vec<Wire>,
    pub bits: Vec<Wire>,
    pub tie: Tie,
}

/// The last holder deals residues modulo q and modulo p, the one before it modulo p only, and holder 0 modulo q only.
pub struct Ties {
    pub terms: Terms,
    pub plan: Plan,
    pub dealt: Vec<Dealt>,
}

pub fn spare(f: usize) -> (Terms, Parties) {
    let (t, preparers) = (Terms { slots: f + 1, ..terms(3 * f + 1, f) }, (1 << (3 * f + 1)) - 1);
    (t, Parties { preparers, outsiders: 0, wide: preparers, narrow: (1 << (f + 1)) - 1, folds: false })
}

impl Ties {
    pub fn new((t, among): (Terms, Parties), lanes: usize) -> Ties {
        let (mut p, mut dealt) = (Program::new(&t, among), Vec::new());
        p.follow();
        let list =
            [(t.n - 1, Ring::Residue), (t.n - 1, Ring::Short), (t.n - 2, Ring::Short), (0, Ring::Residue)];
        for (owner, ring) in list {
            let mut side = |s: usize| {
                p.turn_to(s % t.slots);
                p.source(Family::Known(owner, 0), ring, lanes + s)
            };
            let sides: Vec<_> = (0..t.slots + 1).rev().map(&mut side).collect();
            p.turn_to(t.slots - 1);
            let count = sides.iter().map(|&w| p.count(w)).sum();
            let width = if ring == Ring::Short { 10 } else { 23 };
            let bits: Vec<_> = (0..width).map(|_| p.input(owner, Ring::Bit, count, 1)).collect();
            let (tie, weighed) = (p.tie_parts(&sides), bits.iter().enumerate().map(|(i, &b)| (b, 1 << i)));
            p.numbers(owner, &weighed.collect::<Vec<_>>(), Factors::Direct(tie, 1));
            dealt.push(Dealt { owner, sides, bits, tie });
        }
        Ties { terms: t, plan: p.finish().unwrap(), dealt }
    }

    /// The dealer enters the bits of its residues, where lane at has moved.
    pub fn enter(&self, i: usize, run: &mut Run, at: usize, by: u32) {
        let d = &self.dealt[i];
        let mut v: Vec<u32> = d.sides.iter().flat_map(|&w| run.known_residues(w).to_vec()).collect();
        v[at] = v[at].wrapping_add(by);
        d.bits.iter().enumerate().for_each(|(b, &w)| run.enter_bits(w, plane(&v, b)));
    }
}

impl Play for Ties {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, me: usize, run: &mut Run) -> Result<(), Abort> {
        for i in (0..self.dealt.len()).filter(|&i| self.dealt[i].owner == me) {
            if run.done() == 0 {
                self.enter(i, run, 0, 0);
            }
        }
        Ok(())
    }
}
