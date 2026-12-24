//! Facts, their trees and the signed message (A.2, A.3).
use crate::suite::*;
use base::{Dg, Z};

pub const MAX_CELLS: usize = 32;

pub fn sn(l: &Dg, r: &Dg) -> Dg {
    kh("st", &[*l, *r].concat())
}

/// The public values of cell i.
#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub struct CellFact {
    pub first: u64,
    pub last: u64,
    /// pub + fee in two's complement in the first cell, else 0
    pub out: u64,
    pub root: Dg,
    pub nf: [Dg; 2],
    pub cm: [Dg; 2],
    pub rk: Dg,
    pub lk: Dg,
    pub lk_next: Dg,
}

impl CellFact {
    pub fn words(&self) -> Vec<u64> {
        let d = [self.root, self.nf[0], self.nf[1], self.cm[0], self.cm[1], self.rk, self.lk, self.lk_next];
        [&[2 ^ self.first << 8 ^ self.last << 9, self.out][..], &d.concat()].concat()
    }
    pub fn digest(&self) -> Dg {
        kh("st", &self.words())
    }
}

pub fn part(cov: u64, m: &Dg, r: &Dg) -> Dg {
    kh("st", &[&[4 ^ cov << 32][..], m, r].concat())
}

/// The state of a count of signatures.
#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub struct Tally {
    pub need: u64,
    pub last: u64,
    pub ak: [Dg; 4],
}

pub fn ok(s: &Tally, msg: &Dg) -> Dg {
    kh("st", &[&[8 ^ s.need << 8 ^ s.last << 16][..], msg, &s.ak.concat()].concat())
}

pub fn au(y: &Dg) -> Dg {
    kh("st", &[&[5][..], y].concat())
}

/// R: the policy commitments, with Z for absent cells.
pub fn rk_list(rk: &[Dg]) -> Dg {
    let mut v = rk.to_vec();
    v.resize(MAX_CELLS, Z);
    kh("R", &v.concat())
}

/// m_k
pub fn pinned(k: u64, m: &Dg, block: &Dg) -> Dg {
    list("SCPin", &[[k, 0, 0, 0], *m, *block])
}

/// M
pub fn classes(m: &[Dg; 3]) -> Dg {
    kh("sc", &m.concat())
}

pub fn message(mk: &Dg, mask: u64) -> Dg {
    kh("msg", &[&mk[..], &[mask]].concat())
}

/// The set of the first c cells.
pub fn all_cells(c: usize) -> u64 {
    (1u64 << c) - 1
}

/// The root that an authority proof for a set of cells is released with.
pub fn authority_root(cov: u64, m: &[Dg; 3], rk: &[Dg]) -> Dg {
    sn(&part(cov, &classes(m), &rk_list(rk)), &Z)
}

/// A tree packed to the left, in which an odd value moves up a level; Z if empty.
pub fn packed(v: &[Dg]) -> Dg {
    let mut v = v.to_vec();
    while v.len() > 1 {
        v = v.chunks(2).map(|p| if p.len() == 2 { sn(&p[0], &p[1]) } else { p[0] }).collect();
    }
    v.pop().unwrap_or(Z)
}

/// St of an object: acc is empty for a circuit without accumulator.
pub fn statement(id: u64, rank: u64, reg: &Dg, root: &Dg, acc: &[u64]) -> Dg {
    kh("agg", &[&[id, rank][..], reg, root, acc].concat())
}
