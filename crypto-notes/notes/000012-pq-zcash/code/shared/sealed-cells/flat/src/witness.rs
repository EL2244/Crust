//! What a validator expects, and how a prover lays out the signatures that it is given.
use crate::*;
use base::{Dg, Z};
use values::*;

/// The root of proof number side, under the option of two proofs.
pub fn root_of_side(side: u64, m: &[Dg; 3], rk: &[Dg]) -> Dg {
    let head = 4 | side << 8 | ((rk.len() > 1) as u64) << 9 | all_cells(rk.len()) << 32;
    sn(&kh("st", &[&[head][..], &classes(m), &rk_list(rk)].concat()), &Z)
}
/// rk_0 = KH_rs(rk'_0, Com_sp([c_0]))
pub fn split_commitment(suite: Suite, rk0: &Dg, c0: u64, s: &Mask) -> Dg {
    kh("rs", &[*rk0, suite.com("sp", &[c0, 0, 0, 0], s)].concat())
}

/// The opening of a cell's policy commitment.
#[derive(Clone)]
pub struct Opening {
    pub pol: [Dg; 2],
    pub mask: Mask,
}
impl Opening {
    pub fn rk(&self, suite: Suite) -> Dg {
        policy_commitment(suite, &self.pol[0], &self.pol[1], &self.mask)
    }
}
/// One member's signature on one mask.
#[derive(Clone)]
pub struct Signed<W> {
    pub policy: Policy,
    pub seat: usize,
    pub mask: u64,
    pub class: usize,
    pub sig: W,
}
pub fn bits(x: usize) -> [u64; 4] {
    std::array::from_fn(|i| (x >> i & 1) as u64)
}
impl<W: Clone> Signed<W> {
    pub fn check(&self, nw: bool, nm: bool) -> Check<W> {
        let (kd, uw) = self.policy.members[self.seat];
        Check {
            mask: self.mask,
            class: [(self.class == 1) as u64, (self.class == 2) as u64],
            kd,
            uw,
            seat: bits(self.seat),
            path: self.policy.tree.path(self.seat),
            t: self.policy.t,
            kr: self.policy.tree.root(),
            pol_mask: self.policy.mask,
            nw: nw as u64,
            nm: nm as u64,
            sig: self.sig.clone(),
            raw: None,
        }
    }
}
#[derive(Debug, PartialEq)]
pub enum Refusal {
    Masks,
    Quorum,
    TooMany,
    Opening,
    Share,
}
/// The prover's layout. For each policy and mask it keeps t valid signatures at distinct seats: the first
/// that it was given or, with one mask, those of the lowest seats. It lists the masks by their lowest cell, the policies
/// of a mask in the order of given, which follows the request's refs, and the signatures by seat, and fills the list
/// with copies of the last. With one mask it lists the policies by digest. It verifies r signatures or more, so that its work does not show the quorum.
/// cells[i] opens rk[i], for the cells that the masks cover.
pub fn assemble<S: SignatureCheck>(
    f: &Form, s: &S, m: &[Dg; 3], rk: &[Dg], cells: &[Option<Opening>], given: &[Signed<S::Witness>],
) -> Result<Witness<S::Witness>, Refusal> {
    let valid = |x: &Signed<S::Witness>| {
        let Some((kd, _)) = x.policy.members.get(x.seat) else { return false };
        s.valid(&x.sig, kd, &message(&m[x.class], x.mask)) && x.policy.alg == s.alg()
    };
    let mut list: Vec<(Dg, &Signed<_>)> = given.iter().filter(|x| valid(x)).map(|x| (x.policy.pol, x)).collect();
    for x in given.iter().cycle().take(f.r.saturating_sub(given.len())) {
        std::hint::black_box(valid(x));
    }
    let mut seats = std::collections::HashSet::new();
    list.retain(|(pol, x)| seats.insert((x.mask, x.class, *pol, x.seat)));
    let place = |pol: &Dg, mask: u64| given.iter().position(|y| y.mask == mask && y.policy.pol == *pol);
    if f.masks == Masks::One {
        list.sort_by_key(|(pol, x)| (x.mask, x.class, *pol, x.seat));
    } else {
        list.sort_by_key(|(pol, x)| (x.mask.trailing_zeros(), x.mask, x.class, place(pol, x.mask)));
    }

    let mut w = Witness::empty(0);
    w.rk[..rk.len()].copy_from_slice(rk);
    w.m = *m;
    let (mut cov, mut met) = (0, vec![]);
    for block in list.chunk_by(|a, b| (a.1.mask, a.1.class) == (b.1.mask, b.1.class)) {
        let mask = block[0].1.mask;
        if mask & cov != 0 || mask >> rk.len() != 0 || f.masks == Masks::One && !w.checks.is_empty() {
            return Err(Refusal::Masks);
        }
        cov |= mask;
        let start = w.checks.len();
        for run in block.chunk_by(|a, b| a.0 == b.0) {
            let t = run[0].1.policy.t as usize;
            if t == 0 || run.len() < t {
                continue;
            }
            let mut kept = run[..t].to_vec();
            kept.sort_by_key(|x| x.1.seat);
            for (n, (_, x)) in kept.iter().enumerate() {
                w.checks.push(x.check(n == 0, w.checks.len() == start));
            }
            met.push((mask, run[0].0, w.checks.len() - 1));
        }
        if w.checks.len() == start {
            return Err(Refusal::Quorum);
        }
    }
    let Some(last) = w.checks.last().cloned() else { return Err(Refusal::Quorum) };
    if w.checks.len() > f.r {
        return Err(Refusal::TooMany);
    }
    w.checks.resize(f.r, Check { nw: 1, nm: 0, ..last });
    for i in (0..rk.len()).filter(|i| cov >> i & 1 == 1) {
        let o = cells.get(i).and_then(Option::as_ref).ok_or(Refusal::Opening)?;
        let mut slot = Slot { covered: 1, rk_mask: o.mask, ..Slot::default() };
        for l in 0..2 {
            let at = met.iter().find(|x| x.0 >> i & 1 == 1 && x.1 == o.pol[l]).ok_or(Refusal::Quorum)?;
            slot.pointer[l] = bits(at.2);
        }
        if o.rk(f.suite) != rk[i] && !(f.two && i == 0) {
            return Err(Refusal::Opening);
        }
        w.slots[i] = slot;
    }
    Ok(w)
}

/// A party's place in the layout of a joint transaction.
#[derive(Clone, Copy)]
pub struct Party {
    pub mask: u64,
    pub budget: usize,
}
/// What a party sends the assembler: its checks, padded to its budget, and a slot for each cell of its mask, from the
/// lowest. Pointers count from the share's first check.
#[derive(Clone)]
pub struct Share<W> {
    pub msg: Dg,
    pub checks: Vec<Check<W>>,
    pub slots: Vec<Slot>,
}
fn cells_of(mask: u64) -> impl Iterator<Item = usize> {
    (0..CELLS).filter(move |i| mask >> i & 1 == 1)
}
pub fn share<S: SignatureCheck>(
    f: &Form, s: &S, m: &[Dg; 3], rk: &[Dg], p: Party, cells: &[Option<Opening>], given: &[Signed<S::Witness>],
) -> Result<Share<S::Witness>, Refusal> {
    if given.iter().any(|x| (x.mask, x.class) != (p.mask, 0)) {
        return Err(Refusal::Masks);
    }
    let w = assemble(&Form { r: p.budget, ..*f }, s, m, rk, cells, given)?;
    Ok(Share { msg: message(&m[0], p.mask), slots: cells_of(p.mask).map(|i| w.slots[i].clone()).collect(), checks: w.checks })
}
/// The assembler: tests each share alone, lists them by mask, shifts the pointers and fills the list.
pub fn join<S: SignatureCheck>(
    f: &Form, s: &S, m: &[Dg; 3], rk: &[Dg], shares: &[(Party, Share<S::Witness>)],
) -> Result<Witness<S::Witness>, Refusal> {
    use base::need;
    assert!(f.masks == Masks::PerCheck && !f.two);
    if shares.iter().map(|x| x.0.budget).sum::<usize>() > f.r {
        return Err(Refusal::TooMany);
    }
    let mut blank = Witness::empty(0);
    blank.rk[..rk.len()].copy_from_slice(rk);
    blank.m = *m;
    let (mut w, mut cov, mut order): (_, _, Vec<_>) = (blank.clone(), 0, shares.iter().collect());
    order.sort_by_key(|x| x.0.mask.trailing_zeros());
    for (p, x) in order {
        if p.mask == 0 || p.mask & cov != 0 || p.mask >> rk.len() != 0 {
            return Err(Refusal::Masks);
        }
        cov |= p.mask;
        let n = x.checks.len();
        let at = |q: &[u64; 4]| q.iter().rev().fold(0, |a, b| 2 * a + (*b).min(16) as usize);
        let formed = need("share.msg", x.msg == message(&m[0], p.mask))
            && need("share.budget", n <= p.budget)
            && x.checks.first().is_some_and(|c| need("share.first", c.nw == 1))
            && x.slots.len() == p.mask.count_ones() as usize
            && need("share.inside", x.slots.iter().flat_map(|y| &y.pointer).all(|q| at(q) < n));
        if !formed {
            return Err(Refusal::Share);
        }
        let mut own = blank.clone();
        let set = |(j, c): (usize, &Check<_>)| Check { mask: p.mask, class: [0; 2], nm: (j == 0) as u64, ..c.clone() };
        own.checks = x.checks.iter().enumerate().map(set).collect();
        for (i, y) in cells_of(p.mask).zip(&x.slots) {
            own.slots[i] = Slot { covered: 1, ..y.clone() };
            w.slots[i] = Slot { pointer: y.pointer.map(|q| bits(at(&q) + w.checks.len())), ..own.slots[i].clone() };
        }
        let alone = holds(&Form { r: n, ..*f }, s, &own) == Ok(authority_root(p.mask, m, rk));
        if !need("share.relation", alone) {
            return Err(Refusal::Share);
        }
        w.checks.extend(own.checks);
    }
    let last = w.checks.last().cloned().ok_or(Refusal::Quorum)?;
    w.checks.resize(f.r, Check { nw: 1, nm: 0, ..last });
    Ok(w)
}
