//! The table of an outer proof's own circuit at a point over the field of two words, under the map lam. The
//! map is linear over that field, so a term whose coefficient lies outside it becomes two terms.
use super::*;
use crate::outer::embed::Lam;
use crate::outer::embed::parts;
use crate::subfield::S2;
use crate::table::terms::Template;
use crate::table::terms::Term;
use alloc::collections::BTreeMap;

/// The prepared evaluation of such a table.
pub(crate) struct Plan2 {
    pub(super) pl: Plan<4>,
    /// For each step of the plan, the two parts of its eight values.
    pub(super) es: Vec<[[S2; 8]; 2]>,
    memory: Pool<Vec<S2>>,
}

/// The kept terms, with each coefficient in the field of two words.
fn split_terms(t: &Terms<4>, keep: impl Fn(u32) -> bool) -> Option<Terms<4>> {
    let mut templates = t.templates.clone();
    let mut times_y: BTreeMap<u32, u32> = BTreeMap::new();
    let mut sums: BTreeMap<(u32, u32, [u64; 5]), (Term<4>, S2)> = BTreeMap::new();
    for x in t.terms.iter().filter(|x| keep(x.ty)) {
        let [c0, c1] = parts(x.coef);
        let mut add = |tpl: u32, c: S2| {
            let r = &x.run;
            let first = || (Term { tpl, ..x.clone() }, S2::ZERO);
            sums.entry((x.ty, tpl, [r.r0, r.sr, r.c0, r.sc, r.len])).or_insert_with(first).1 += c
        };
        add(x.tpl, c0);
        if c1 != S2::ZERO {
            let old = t.templates.get(x.tpl as usize)?;
            let tpl = *times_y.entry(x.tpl).or_insert_with(|| {
                let entries = old.entries.iter().map(|&(s, r, c, e)| (s, r, c, e.mul_y())).collect();
                templates.push(Template { rb: old.rb, entries });
                templates.len() as u32 - 1
            });
            add(tpl, c1)
        }
    }
    let kept = sums.into_values().filter(|s| s.1 != S2::ZERO);
    Some(Terms {
        mu_max: t.mu_max,
        m_max: t.m_max,
        lty: t.lty,
        types: t.types.clone(),
        templates,
        terms: kept.map(|(x, c)| Term { coef: E([c.0[0], c.0[1], 0, 0]), ..x }).collect(),
    })
}

/// The parts of the memory.
pub(super) struct Parts<'a> {
    pub(super) tmp: &'a mut [S2],
    pub(super) ta: &'a mut [S2],
    pub(super) tb: &'a mut [S2],
    pub(super) tv: &'a mut [S2],
    pub(super) tl: &'a mut [S2],
    pub(super) tw: &'a mut [S2],
    pub(super) kap: &'a mut [S2],
    pub(super) to: &'a mut [S2],
    pub(super) to8: &'a mut [S2],
    pub(super) tt: &'a mut [S2],
    pub(super) coa: &'a mut [S2],
    pub(super) cob: &'a mut [S2],
    pub(super) fac: &'a mut [S2],
}

impl Plan2 {
    /// The plan of the terms of one table, or none if the list is malformed or too large.
    pub(crate) fn new(t: &Terms<4>, ty: u32) -> Option<Self> {
        Self::with(t, ty, COARSE)
    }
    /// The plan of all terms.
    pub(crate) fn of_all(t: &Terms<4>) -> Option<Self> {
        Self::kept(t, |_| true, COARSE)
    }
    pub(crate) fn with(t: &Terms<4>, ty: u32, coarse: u32) -> Option<Self> {
        Self::kept(t, |y| y == ty, coarse)
    }
    fn kept(t: &Terms<4>, keep: impl Fn(u32) -> bool, coarse: u32) -> Option<Self> {
        t.check_form().ok()?;
        let pl = Plan::with_wires(&split_terms(t, keep)?, |_| true, coarse, true)?;
        let both =
            |e: &[[u64; 8]; 4]| -> [[S2; 2]; 8] { core::array::from_fn(|k| parts(E(e.map(|l| l[k])))) };
        let es = pl.es.iter().map(|(_, e)| both(e)).map(|p| [p.map(|x| x[0]), p.map(|x| x[1])]).collect();
        Some(Self { pl, es, memory: Pool::default() })
    }
    fn sizes(&self) -> [usize; 13] {
        let pl = &self.pl;
        let (nat, nb, (nca, ncb)) = (pl.nat(), pl.nb, pl.coarse_blocks());
        [
            8 * (nat.max(nb).max(8) + 2),
            8 * nat + pl.sa.len() + 1,
            8 * nb + pl.sb.len() + 1,
            pl.diag.len() + pl.cdiag.len(),
            8 * pl.octs.len(),
            pl.wts.len(),
            pl.ntpl + 1,
            (8 * (pl.ob[0].len() + pl.ob[1].len())).max(1),
            8 * pl.ob[2].len(),
            pl.stpl.len() + 1,
            8 * nca,
            8 * ncb,
            16 * pl.rbs.len(),
        ]
    }
    /// lam of the value at p, or none where the processor lacks the instructions.
    pub(crate) fn eval(&self, p: &[S2], lam: &Lam) -> Option<S2> {
        self.memory.with(|m| self.eval_in(p, lam, m))
    }
    /// eval in the caller's memory. Each slot is written before it is read.
    pub(crate) fn eval_in(&self, p: &[S2], lam: &Lam, memory: &mut Vec<S2>) -> Option<S2> {
        let level = crate::cpu::level();
        if p.len() != self.pl.vars() || !planned() {
            return None;
        }
        // Each part starts on a line of 64 bytes.
        let size = self.sizes();
        let need = size.iter().map(|n| n.next_multiple_of(4)).sum::<usize>() + 3;
        if memory.len() < need {
            memory.resize(need, S2([UNWRITTEN; 2]))
        }
        let skip = memory.as_ptr().align_offset(64).min(3);
        let mut rest = &mut memory[skip..];
        let [tmp, ta, tb, tv, tl, tw, kap, to, to8, tt, coa, cob, fac] = size.map(|n| {
            let (part, after) = core::mem::take(&mut rest).split_at_mut(n.next_multiple_of(4));
            rest = after;
            &mut part[..n]
        });
        let parts = Parts { tmp, ta, tb, tv, tl, tw, kap, to, to8, tt, coa, cob, fac };
        // SAFETY: level 3 has the instructions that module wide enables, level 2 those of narrow
        // (cpu::decide), and planned() promises those of quarter. Each run is a safe function but for these
        // instructions.
        Some(unsafe {
            match level {
                3 => wide::run(self, parts, p, lam),
                2 => narrow::run(self, parts, p, lam),
                _ => quarter::run(self, parts, p, lam),
            }
        })
    }
}
