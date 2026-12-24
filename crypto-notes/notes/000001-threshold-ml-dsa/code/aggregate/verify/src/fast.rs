//! Kernels on vector instructions for the tables of a check (aggregate-proof-system.md, section 6). Module
//! wide builds them for AVX-512, narrow for AVX2 and quarter for SSE2. Each gives the value of a portable
//! function, and a system is loaded only if the two agree at points drawn from its key.
//!
//! A plan regroups the value of a term list as a sum over classes (set of tables, selector, limb) of sums
//! over segments of T(segment) kappa(template). A segment is the part of a template with one selector and one
//! limb, and T sums entries of the outer table of the low coordinates. kappa sums the runs of a template by
//! their weights: long diagonals from contiguous loads, very long ones through coarse tables, and the rest
//! point by point, eight groups side by side.
//!
//! The kernels index raw memory. Their safety rests on Plan::bounded, which tests each index of a plan
//! against its part of the memory.
#![allow(clippy::duplicate_mod, reason = "each width builds the same kernels")]
use crate::field::E;
use crate::table::terms::Terms;
use alloc::vec::Vec;
use core::arch::x86_64::*;

/// The bits of a template's columns.
const CB: usize = 6;
/// Diagonals of this length or more are summed by blocks.
const LONG: u32 = 5;
/// Diagonals of this length or more are summed through the coarse tables.
const COARSE: u32 = 72;
/// The most points that one lane of an octet takes.
const STEPS: usize = 12;
/// The most high coordinates of rows or columns.
const MAX_HIGH: u32 = 18;
/// A cap on a plan's points, tested only before a whole run is listed point by point. A plan can exceed it.
const MAX_POINTS: usize = 1 << 22;

/// Eight groups of points that run side by side.
struct Oct {
    steps: u32,
    at: u32,
    hasv: bool,
    unit: bool,
    wt: [u32; 8],
    tpl: [u32; 8],
}
/// The prepared evaluation of one term list.
pub struct Plan<const D: usize> {
    mu: usize,
    m: usize,
    lty: usize,
    rbs: Vec<usize>,
    /// Blocks of eight of the row tables and of the column table, and the first slot of each row table.
    na: Vec<usize>,
    nb: usize,
    a0: Vec<usize>,
    /// For each block: bit 0 if diagonals read it, bit 1 if its slots are read.
    use_a: Vec<u8>,
    use_b: Vec<u8>,
    /// Sums of ranges added to the tables: first slot, stride and length.
    sa: Vec<[u32; 3]>,
    sb: Vec<[u32; 3]>,
    /// Long diagonals: first row slot, first column slot and length.
    diag: Vec<[u32; 3]>,
    /// Diagonals of the coarse tables, with the factor that the low three coordinates give.
    cdiag: Vec<[u32; 3]>,
    cfac: Vec<[u32; 8]>,
    /// Adds a value of a diagonal to the slot of its group.
    vadd: Vec<[u32; 2]>,
    octs: Vec<Oct>,
    pts: Vec<[[u32; 8]; 2]>,
    /// Weights: a set of tables and a coefficient.
    wts: Vec<(Vec<u32>, E<D>)>,
    common: Option<Vec<u32>>,
    /// Sets of tables that apply to a whole class.
    sets: Vec<Vec<u32>>,
    ntpl: usize,
    /// Blocks of the outer tables: row width, row and block of columns.
    ob: [Vec<[u8; 3]>; 3],
    /// Segments by length: the slot and the end of its items.
    segs: Vec<[u32; 2]>,
    items: Vec<u32>,
    /// Segments with coefficients in K.
    ksegs: Vec<[u32; 2]>,
    chunks: Vec<(u32, [u64; 8])>,
    /// Entries of the outer tables times a coefficient in K or in E, eight segments side by side.
    ko: Vec<([u32; 8], u32)>,
    ks: Vec<([u32; 8], [u64; 8])>,
    eo: Vec<([u32; 8], u32)>,
    es: Vec<([u32; 8], [[u64; 8]; D])>,
    /// Classes: set of tables, selector, limb and end. Then the template of each segment.
    classes: Vec<(u32, u8, u8, u32)>,
    stpl: Vec<u32>,
}

/// The lane in which sum k of a batch of eight lands.
fn lane_of(k: usize) -> usize {
    (k & !7) + 2 * (k & 3) + (k >> 2 & 1)
}
fn is_k<const D: usize>(e: E<D>) -> bool {
    e.0[1..].iter().all(|&x| x == 0)
}

/// Whether whole term lists take their plans.
pub fn available() -> bool {
    crate::cpu::path() == 3
}
/// Whether the parts of a term list take their plans.
pub(crate) fn planned() -> bool {
    quarter::usable()
}

#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Line([u64; 8]);
/// What new memory holds. It is not zero, so that the tests at loading see a read of a word that the
/// evaluation did not write.
const UNWRITTEN: u64 = 0xa5c3_96f0_5a3c_690f;
/// The memory of an evaluation. Each evaluation writes a word before it reads it.
#[derive(Default)]
pub struct Scratch(Vec<Line>);

/// The plans of a term list: one for the whole list, and one for each table, which serves a point whose table
/// coordinates are bits.
pub struct Plans<const D: usize> {
    whole: Option<Plan<D>>,
    pub(crate) by_type: Vec<Option<Plan<D>>>,
    lty: usize,
    np: usize,
}
/// The most table coordinates for which each table gets a plan.
const EAGER_LTY: usize = 4;
impl<const D: usize> Plans<D> {
    pub fn new(t: &Terms<D>) -> Self {
        let lty = t.lty as usize;
        let by_type = if lty <= EAGER_LTY {
            (0..1u32 << lty).map(|c| Plan::new(t, |ty| ty == c)).collect()
        } else {
            Vec::new()
        };
        Self { whole: Plan::new(t, |_| true), by_type, lty, np: (t.mu_max + t.m_max) as usize + 2 + lty }
    }
    /// The value of the list at p, or none where no plan applies.
    pub fn eval(&self, p: &[E<D>]) -> Option<E<D>> {
        let lty = self.lty;
        if !available() || p.len() != self.np {
            return None;
        }
        let bits = &p[p.len() - lty..];
        let by_type = !self.by_type.is_empty() && bits.iter().all(|&b| b == E::ZERO || b == E::ONE);
        let plan = if by_type {
            let code: usize = bits.iter().enumerate().map(|(i, &b)| ((b == E::ONE) as usize) << i).sum();
            self.by_type.get(code)?.as_ref()?
        } else {
            self.whole.as_ref()?
        };
        let v = plan.eval(p, &mut Scratch::default())?;
        Some(v)
    }
    pub(crate) fn has_by_type(&self) -> bool {
        !self.by_type.is_empty()
    }
}

macro_rules! il {
    ($i:item) => {
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        $i
    };
}

mod narrow;
mod plan;
pub(crate) mod planes;
mod pool;
mod quarter;
pub(crate) mod two;
mod wide;
pub(crate) use narrow::keys as keys_narrow;
pub(crate) use narrow::messages as messages_narrow;
pub(crate) use pool::Pool;
pub(crate) use quarter::messages as messages_quarter;
use wide::eval512;
pub(crate) use wide::keys;
pub(crate) use wide::messages;

#[cfg(test)]
mod tests;
