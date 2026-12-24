//! Chains and joins: from signatures to the released authority proof.
use crate::relation::*;
use crate::*;
use step::{Coins, Object, Registry};
use values::signature::Signature;
use values::*;

/// What the statement of Au covers.
#[derive(Clone, Debug, Default)]
pub struct Subject {
    pub m: [Dg; 3],
    pub rk: Vec<Dg>,
    /// the public part of the bridge for each cell, if the form has one
    pub bridge: Vec<[u64; 15]>,
    /// the slots under R, if the form has fewer than 32
    pub slots: Option<usize>,
}

impl Subject {
    pub fn r(&self) -> Dg {
        let mut w = self.rk.concat();
        w.resize(4 * self.slots.unwrap_or(MAX_CELLS), 0);
        if self.bridge.is_empty() { kh("R", &w) } else { bridged_list(&self.rk, &self.bridge) }
    }
    pub fn part(&self, cov: u64) -> Dg {
        part(cov, &classes(&self.m), &self.r())
    }
    /// The root of a released proof for the cells in cov.
    pub fn root(&self, cov: u64) -> Dg {
        sn(&self.part(cov), &Z)
    }
}

/// A policy with the signatures of t members, by rising index.
#[derive(Clone, Debug)]
pub struct Quorum {
    pub policy: Policy,
    pub signed: Vec<(usize, Signature)>,
}

/// The opening of one cell's rk.
#[derive(Clone, Debug, Default)]
pub struct CellOpening {
    pub cell: usize,
    pub pol: [Dg; 2],
    pub mask: Mask,
    pub pad: [u64; 15],
}

/// A mask of cells with its class, its one to four quorums and the openings of its cells.
#[derive(Clone, Debug)]
pub struct Masked {
    pub class: usize,
    pub quorums: Vec<Quorum>,
    pub cells: Vec<CellOpening>,
}

impl Masked {
    pub fn mask(&self) -> u64 {
        self.cells.iter().fold(0, |m, o| m | 1 << o.cell)
    }
    pub fn message(&self, s: &Subject) -> Dg {
        message(&s.m[self.class], self.mask())
    }
    fn seats(&self, s: &Subject) -> Vec<Seat> {
        let msg = self.message(s);
        let of = |q: &Quorum| -> Vec<Seat> {
            q.signed.iter().enumerate().map(|(i, x)| Seat::signed(&q.policy, x.0, i == 0, &msg, &x.1)).collect()
        };
        self.quorums.iter().flat_map(of).collect()
    }
}

/// The state after an active Signer.
fn counted(mut t: Tally, s: &Seat, pol: &Dg) -> Tally {
    if s.new == 1 {
        t = Tally { need: s.t, last: 0, ak: [*pol, t.ak[0], t.ak[1], t.ak[2]] };
    }
    Tally { need: t.need.wrapping_sub(1), last: s.idx + 1, ak: t.ak }
}

/// The witnesses of a chain: an Au0, or none where NULL serves, and then the Au steps.
#[derive(Clone, Debug)]
pub struct Plan {
    pub start: Option<Start>,
    pub steps: Vec<Step>,
}

/// A step that reads the finished cells cov of its child, if any, and neither counts nor closes.
pub fn idle(p: &Params, s: &Subject, cov: u64, right: &Dg) -> Step {
    let mut open = vec![Opening::default(); s.bridge.len()];
    open.iter_mut().zip(&s.bridge).for_each(|(o, b)| o.bridge.public = *b);
    Step { m: s.m, rk: s.rk.clone(), on_p: (cov > 0) as u64, p: s.part(cov), o: *right, cov, seat: Seat::idle(p), open,
        ..Default::default() }
}

pub fn plan(p: &Params, s: &Subject, masks: &[Masked]) -> Plan {
    let (mut start, mut steps, mut cov) = (None, vec![], 0);
    // the halves of the last root
    let (mut left, mut right) = (Z, Z);
    for (n, mk) in masks.iter().enumerate() {
        let (msg, mut seats, mut tally) = (mk.message(s), mk.seats(s), Tally::default());
        let pol = |x: &Seat| policy(p.suite, p.alg, x.t, &x.kr, &x.mask);
        let mut counting = false;
        if n == 0 && seats.len() >= 2 {
            let first: Vec<Seat> = seats.drain(..4.min(seats.len() - 1)).collect();
            first.iter().for_each(|x| tally = counted(tally, x, &pol(x)));
            let all = std::array::from_fn(|i| first.get(i).cloned().unwrap_or_else(|| Seat::idle(p)));
            start = Some(Start { msg, seats: all, keep: 1 });
            (right, counting) = (ok(&tally, &msg), true);
        }
        let total = seats.len();
        for (i, seat) in seats.into_iter().enumerate() {
            let mut w = Step { p: left, on_o: counting as u64, state: tally, msg, ..idle(p, s, cov, &right) };
            tally = counted(tally, &seat, &pol(&seat));
            w.seat = seat;
            if i + 1 == total {
                w.close[mk.class] = 1;
                w.mask = (0..MAX_CELLS).map(|i| mk.mask() >> i & 1).collect();
                w.replace = std::array::from_fn(|j| (tally.ak[j + 1] == Z) as u64);
                w.open.resize(MAX_CELLS, Opening::default());
                for o in &mk.cells {
                    let at = |q: &Dg| tally.ak.iter().position(|a| a == q).unwrap_or(0) as u64;
                    let slot = &mut w.open[o.cell];
                    (slot.pick, slot.mask, slot.bridge.pad) = (o.pol.map(|q| [at(&q) & 1, at(&q) >> 1]), o.mask, o.pad);
                }
                cov |= mk.mask();
                right = Z;
            } else {
                w.keep = 1;
                (right, counting) = (ok(&tally, &msg), true);
            }
            left = s.part(cov);
            steps.push(w);
        }
    }
    Plan { start, steps }
}

pub struct Prover<'a> {
    pub r: &'a Registry,
    pub p: Params,
    pub null: Object,
}

impl<'a> Prover<'a> {
    pub fn new(r: &'a Registry, p: Params) -> Prover<'a> {
        let null = r.step(AU0, 0, &[], &Start::null(&p), &Coins::default()).expect("NULL");
        Prover { r, p, null }
    }
    /// Proves a plan. The last step takes the rank of release, and the others the least rank.
    pub fn chain(&self, plan: &Plan, release: u64, coins: &Coins) -> Option<Object> {
        let mut a = match &plan.start {
            Some(w) => self.r.step(AU0, 0, &[], w, coins)?,
            None => self.null.clone(),
        };
        for (i, w) in plan.steps.iter().enumerate() {
            let rank = if i + 1 == plan.steps.len() { release } else { a.rank + 1 };
            a = self.r.step(AU, rank, &[&a], w, coins)?;
        }
        Some(a)
    }
    /// A lone wallet's authority proof.
    pub fn prove(&self, s: &Subject, masks: &[Masked], coins: &Coins) -> Option<Object> {
        self.chain(&plan(&self.p, s, masks), RELEASE, coins)
    }
    /// A party's part of a joint transaction.
    pub fn prove_part(&self, s: &Subject, masks: &[Masked], coins: &Coins) -> Option<Object> {
        self.chain(&plan(&self.p, s, masks), PARTY, coins)
    }
    /// The joiner's test of a part.
    pub fn accept_part(&self, s: &Subject, cov: u64, a: &Object) -> bool {
        base::need("part.id", a.id == AU) && base::need("part.rank", a.rank == PARTY)
            && base::need("part.root", a.root == s.root(cov)) && base::need("part.check", self.r.check(a))
    }
    /// Joins 2 to 16 parts, each with its set of cells, into the released proof.
    pub fn join(&self, s: &Subject, parts: &[(u64, Object)], coins: &Coins) -> Option<Object> {
        if parts.len() < 2 || !parts.iter().all(|(cov, a)| self.accept_part(s, *cov, a)) {
            return None;
        }
        let (m, r) = (classes(&s.m), s.r());
        let mut row = parts.to_vec();
        while row.len() > 1 {
            let mut up = vec![];
            for pair in row.chunks(2) {
                let [a, b] = pair else {
                    up.push(pair[0].clone());
                    continue;
                };
                let w = Join { m, r, cov: [a.0, b.0], ..Default::default() };
                let kids = [&a.1, &b.1];
                let j = self.r.step(J, self.r.least_rank(J, &kids), &kids, &w, coins)?;
                up.push((a.0 | b.0, self.r.step(ARR, j.rank + 1, &[&j], &(), coins)?));
            }
            row = up;
        }
        self.r.step(AU, RELEASE, &[&row[0].1], &idle(&self.p, s, row[0].0, &Z), coins)
    }
}
