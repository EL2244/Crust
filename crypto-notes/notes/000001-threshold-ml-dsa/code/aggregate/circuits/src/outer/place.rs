//! The placement: where the items that a recording (context::Shape) makes sit in a layout (the banks, free
//! columns and row instances of the constraint system, aggregate-proof-system.md section 5).
//!
//! A placement only permutes the recorded items, so the relation does not depend on it: valid() checks that
//! items stay apart, words lie in free columns with the limbs of an element side by side in one instance,
//! plain rows lie at t = 0 (never at address 0) and groups at t = 1, and that is exactly when the placed
//! matrices state the recorded relation. Everything else here searches for a placement under which one block
//! of matrix entries (a template) repeats along runs of instances, so that the term list of section 6 is
//! short:
//! - Consecutive iterations of a loop with the same allocations form a level. An array holds the items that
//!   the iterations of a level allocate directly: the k-th item of a kind is its slot, and the indices of the
//!   enclosing levels are its digits. Everything outside loops is array 0. A level may be inlined, so that
//!   its items become further slots of the enclosing array.
//! - The mode of an array maps digits to (line, position). p values of one digit share a line (p = 1 for
//!   arrays with calls or groups), and one digit runs fastest along the lines, forwards or backwards. Each
//!   (slot, position) gets a column (ED adjacent columns for an element) or a row, the same in every line, in
//!   a block of consecutive instances at any offset. Modes and inlining are chosen by counting runs and
//!   template entries in index space.
//! - Unless a Memo places it, a slot of calls takes a block when its first call runs. Where rows fit, the
//!   call at instance n owns row instance n. Narrow arrays try the AND banks first, and wide ones do so if
//!   room is short. Rows that read the same instances tend to share a row instance. A Memo keeps choices.
use crate::det::HashMap;

use super::context::Circuit;
use super::context::Mark;
use super::context::Placement;
use super::context::Shape;
use super::layout::ANDS;
use super::layout::COLS;
use super::layout::Layout;
use rayon::prelude::*;
mod loops;
use loops::*;
mod maps;
use maps::*;
mod lines;
mod plan;
use lines::*;
mod cluster;
mod columns;
mod rows;

/// The kinds of items: words, calls, AND slots, plain rows, groups and linear rows.
const KW: usize = 0;
const KU: usize = 1;
const KA: usize = 2;
const KP: usize = 3;
const KG: usize = 4;
const KL: usize = 5;
/// The kind of a column outside the six kinds of items: words of the statement.
const KF: usize = 6;
/// The price of one link, in template entries (the cost model of the prover's evaluator of term lists).
const LINK: usize = 20;
/// No item, no array or no place.
const NONE: u32 = u32::MAX;
/// The height above which an array with neither calls nor groups is laid at a wider pitch.
const TALL: u32 = 64;
/// Counts of the six kinds of items.
type Cnt = [u32; 6];
fn cnt(m: &Mark) -> Cnt {
    [m.wires, m.calls, m.ands, m.rows, m.groups, m.lins]
}
fn mask(w: u32) -> u64 {
    if w >= 64 { !0 } else { (1u64 << w) - 1 }
}
/// The positions where w adjacent bits of m are set.
#[inline]
fn runs(m: u64, w: u32) -> u64 {
    let (mut r, mut k) = (m, 1);
    while k < w {
        let s = k.min(w - k);
        r &= r >> s;
        k += s
    }
    r
}
fn lg(n: usize) -> usize {
    n.max(1).next_power_of_two().trailing_zeros() as usize
}

/// One matrix entry in index space: the row item (array, kind, row in the template, selector, slot, digits,
/// owning call), the column item (array, slot, digits, column kind) and a digest of the coefficient.
#[derive(Clone, Copy)]
struct En {
    ra: u32,
    rk: u8,
    rr: u8,
    sel: u8,
    ck: u8,
    rs: u32,
    rj: u32,
    ru: u32,
    ca: u32,
    cs: u32,
    cj: u32,
    cc: u8,
    co: u64,
}
/// A matrix entry as recorded: row kind, row, row in the group, selector, column (kind, item, column) and a
/// digest of the coefficient.
type Raw = (u8, u32, u8, u8, (u8, u32, u8), u64);
/// The key under which a Memo keeps a choice of columns.
type ColsKey = (u64, Vec<(u32, u32)>);
/// The key under which a Memo keeps a choice of rows.
type RowsKey = Vec<(u64, u32, [u32; 6])>;
/// For one kind of row (plain rows, groups or linear rows): each row's start in the list, and the column
/// items (kind, item) that the rows read.
type Refs = (Vec<u32>, Vec<(u8, u32)>);

/// Choices made for earlier circuits, by the names of levels and slots, so that equal code gets equal
/// templates.
#[derive(Clone, Default)]
pub struct Memo {
    mode: HashMap<u64, Mode>,
    inline: HashMap<(u64, u32), bool>,
    cols: HashMap<ColsKey, Vec<u32>>,
    rows: HashMap<RowsKey, Vec<Ln>>,
    /// For single slots, by name, pitch and position: a label of the block or row instance, and the column or
    /// row in it.
    slot: HashMap<(u64, u32, u32), (u32, u32)>,
    labels: u32,
    /// By the size of banks: the height, first instance and column of each band of calls, words, AND slots
    /// and rows.
    at: HashMap<usize, Abs>,
}
/// Places by name, pitch and position: height, first instance and column.
type Abs = HashMap<(u64, u32, u32), (u32, u32, u32)>;
impl Memo {
    /// Adds what another memo knows and this one does not.
    fn absorb(&mut self, o: Self) {
        for (k, v) in o.mode {
            self.mode.entry(k).or_insert(v);
        }
        for (k, v) in o.inline {
            self.inline.entry(k).or_insert(v);
        }
        for (k, v) in o.cols {
            self.cols.entry(k).or_insert(v);
        }
        for (k, v) in o.rows {
            self.rows.entry(k).or_insert(v);
        }
        for (k, v) in o.slot {
            self.slot.entry(k).or_insert(v);
        }
        for (k, v) in o.at {
            let a = self.at.entry(k).or_default();
            for (k, v) in v {
                a.entry(k).or_insert(v);
            }
        }
        self.labels = self.labels.max(o.labels);
    }
}

/// The part of a placement that does not depend on the layout: the tree of loops, the arrays and their modes.
pub struct Plan {
    wsz: Vec<u8>,
    wstart: Vec<u32>,
    words: usize,
    count: [usize; 6],
    nstmt: usize,
    lin_call: Vec<(u32, u8)>,
    lvs: Vec<Lv>,
    arrs: Vec<Arr>,
    own: [Vec<(u32, u32, u32)>; 6],
    /// The column items that each plain row, group and linear row reads.
    refs: [Refs; 3],
    /// A name for each slot: the site path, kind, size and rank among the slots of that site.
    names: Vec<[Vec<u64>; 6]>,
    /// The names of the inlined levels.
    inlined: Vec<u64>,
    memo: std::sync::Mutex<Memo>,
}

struct Columns {
    wire: Vec<u32>,
    call: Vec<u32>,
    and: Vec<u32>,
    maps: Vec<Map>,
    cols: Vec<(ColsKey, Vec<u32>)>,
    pieces: Vec<Vec<Piece>>,
    wide: Vec<(usize, usize)>,
    modes: Vec<Mode>,
}
#[derive(Clone, Default)]
struct Ln {
    p: Vec<(u32, u32, u32)>,
    l: Vec<(u32, u32, u32)>,
    g: Option<(u32, u32)>,
    u: Option<(u32, u32)>,
    fixed: usize,
    done: bool,
}

impl Plan {
    fn assemble(&self, c: Columns, [row, group, lin]: [Vec<u32>; 3]) -> Placement {
        let mut tags: [Vec<u32>; 6] = core::array::from_fn(|k| self.own[k].iter().map(|o| o.0).collect());
        tags[KW] = self.own[KW]
            .iter()
            .zip(&self.wsz)
            .flat_map(|(o, &s)| core::iter::repeat_n(o.0, s as usize))
            .collect();
        Placement { wire: c.wire, call: c.call, and: c.and, row, group, lin, tags }
    }
    /// The placement in a layout, if it fits.
    pub fn place(&self, lay: &Layout) -> Option<Placement> {
        self.place_within(lay, 1 << lay.mi)
    }
    /// The placement in a layout with all rows in the first n row instances, which must hold the instances of
    /// the layout's calls; None if it does not fit.
    pub fn place_within(&self, lay: &Layout, n: usize) -> Option<Placement> {
        assert!(n <= 1 << lay.mi && n >= lay.calls().min(1 << lay.mi));
        let mut c = self.columns(lay)?;
        let r = self.rows_within(lay, &mut c, n)?;
        Some(self.assemble(c, r))
    }
    /// The layout in which the placement fits, and the placement in it. Among the layouts that it tries, the
    /// shortest committed witness wins, and the rank in the body settles ties.
    pub fn fit(&self, g: &Goal) -> (Layout, Placement) {
        let sl = lg(self.nstmt).max(6).max(g.sl);
        let mi0 = lg(self.count[KG])
            .max(lg((self.count[KP] + 1).div_ceil(16)))
            .max(lg(self.count[KL].div_ceil(32)));
        let maps = self.maps();
        let mut best: Option<(Layout, Columns)> = None;
        // Fewest committed words, then fewest rounds of the Keccak layers, banks padded by at most a
        // sixteenth, then the largest banks.
        let rank = |l: &Layout| {
            (
                l.top(),
                l.lu + l.lb_front(),
                ((l.nb + l.na) << l.lu) * 16 > (self.count[KU] + self.count[KA].div_ceil(ANDS)) * 17,
                std::cmp::Reverse(l.lu),
            )
        };
        for lu in (g.lu.0..=g.lu.1).rev() {
            let u = 1usize << lu;
            let (nb, na0) = (self.count[KU].div_ceil(u), self.count[KA].div_ceil(ANDS * u));
            let Some(na) = (na0..na0 + 64).find(|&na| {
                self.ands(&Layout { mu: 31, lu, nb, na, mi: mi0, sl, cut: 0 }, &maps, &Abs::default())
                    .is_some()
            }) else {
                continue;
            };
            let spare = u * 40 * na;
            let least =
                COLS * (((nb + na) << lu) + self.words.saturating_sub(spare).div_ceil(COLS)) + (1 << sl);
            'mu: for mu in lg(least).max(lu + 6).max(sl + 1)..=lg(least).max(lu + 6).max(sl + 1) + 1 {
                let step = match g.k0 {
                    Some(k) => (COLS << lu).max(1 << sl).max(1 << mu.saturating_sub(k)),
                    None => 1 << mu,
                };
                let mut top = least.max((1 << (mu - 1)) + 1).next_multiple_of(step);
                while top <= 1 << mu {
                    let lay = Layout { mu, lu, nb, na, mi: mi0, sl, cut: (1 << mu) - top };
                    if best.as_ref().is_some_and(|b| rank(&b.0) <= rank(&lay)) {
                        break 'mu;
                    }
                    if lay.valid()
                        && let Some(c) = self.columns(&lay)
                    {
                        best = Some((lay, c));
                        break 'mu;
                    }
                    top += step;
                }
            }
        }
        let (mut lay, mut c) = best.expect("no layout fits");
        loop {
            if let Some(r) = self.rows(&lay, &mut c) {
                return (lay, self.assemble(c, r));
            }
            lay.mi += 1;
            assert!(lay.mi < 24, "rows do not fit");
        }
    }
}
/// What fit may choose.
#[derive(Clone, Copy, Debug)]
pub struct Goal {
    /// The range of lu, the log of the instances of a bank.
    pub lu: (usize, usize),
    /// The least log of the statement region.
    pub sl: usize,
    /// With Some(k), the cut keeps whole columns of 2^(mu - k) words, the columns of the first level of the
    /// opening; with None, no words are cut.
    pub k0: Option<usize>,
}
impl Default for Goal {
    fn default() -> Self {
        Self { lu: (4, 6), sl: 6, k0: None }
    }
}

/// What a placement must keep for the placed circuit to state the recorded relation: calls apart and in call
/// banks, AND slots apart and in AND banks, words apart and in free columns with the limbs of an element in
/// adjacent columns of one instance, plain rows apart at t = 0 and never at address 0, groups apart, linear
/// rows apart, and all inside the layout. The error names the first kind of item that breaks it.
pub fn valid(sh: &Shape, lay: &Layout, p: &Placement) -> Result<(), &'static str> {
    let apart = |v: &[u32]| {
        let mut s = v.to_vec();
        s.sort_unstable();
        s.windows(2).all(|w| w[0] != w[1])
    };
    let c = sh.counts();
    // The bounds of the stack (section 6). From m = 32 on, the row shifts below would overflow a u32.
    if !lay.valid() || lay.mu > 29 || lay.m() > 30 {
        return Err("layout");
    }
    if [p.wire.len(), p.call.len(), p.and.len(), p.row.len(), p.group.len(), p.lin.len()]
        != [c.words, c.calls, c.ands, c.rows, c.groups, c.lins]
    {
        return Err("counts");
    }
    let (a1, a2) = ((lay.nb << lay.lu) as u32, ((lay.nb + lay.na) << lay.lu) as u32);
    if !apart(&p.call) || !p.call.iter().all(|&n| n < a1) {
        return Err("calls");
    }
    if !apart(&p.and) || !p.and.iter().all(|&s| a1 <= s / ANDS as u32 && s / (ANDS as u32) < a2) {
        return Err("AND slots");
    }
    if !apart(&p.wire) || !p.wire.iter().all(|&a| lay.free(a as usize / COLS) >> (a as usize % COLS) & 1 == 1)
    {
        return Err("words");
    }
    let mut o = 0;
    for &s in &sh.wsz {
        let w = &p.wire[o..o + s as usize];
        if w.iter().enumerate().any(|(i, &a)| a != w[0] + i as u32 || a / COLS as u32 != w[0] / COLS as u32) {
            return Err("elements");
        }
        o += s as usize
    }
    if !apart(&p.row) || !p.row.iter().all(|&x| x != 0 && x >> 4 & 1 == 0 && x >> lay.m() == 0) {
        return Err("plain rows");
    }
    if !apart(&p.group) || !p.group.iter().all(|&n| n >> lay.mi == 0) {
        return Err("groups");
    }
    if !apart(&p.lin) || !p.lin.iter().all(|&x| x >> lay.m() == 0) {
        return Err("linear rows");
    }
    if c.stmt > 1 << lay.sl {
        return Err("statement");
    }
    Ok(())
}
fn done(sh: Shape, lay: Layout, p: Placement) -> Circuit {
    valid(&sh, &lay, &p).expect("placement");
    sh.finish_placed(lay, p)
}
/// Plans and places a recording, in the given layout or in the shortest one that the goal allows.
pub fn solve(
    sh: &mut Shape,
    g: &Goal,
    lay: Option<Layout>,
    memo: &Memo,
) -> Option<(Plan, Layout, Placement)> {
    sh.flush();
    let plan = Plan::with(sh, memo.clone());
    let (l, p) = match lay {
        Some(l) => (l, plan.place(&l)?),
        None => plan.fit(g),
    };
    Some((plan, l, p))
}
/// Ends a recording with its placement, in the given layout or in the shortest one that the goal allows,
/// following and extending the memo of the circuits placed before; None if it does not fit the given layout.
pub fn place_with(mut sh: Shape, g: &Goal, lay: Option<Layout>, memo: &mut Memo) -> Option<Circuit> {
    let (plan, l, p) = solve(&mut sh, g, lay, memo)?;
    memo.absorb(plan.memo());
    Some(done(sh, l, p))
}
/// Ends a recording in the shortest layout that the goal allows, with a memo of its own.
pub fn place_fit(sh: Shape, g: &Goal) -> Circuit {
    place_with(sh, g, None, &mut Memo::default()).unwrap()
}

#[cfg(test)]
mod tests {
    use super::super::context::Ctx;
    use super::*;

    /// Two items of each kind.
    fn recorded() -> Shape {
        let mut c = Shape::new();
        for _ in 0..2 {
            let (x, id) = (c.stmt_word(1, 0), c.open_call());
            (17..25).for_each(|l| c.slot_fix(id, l, &x));
            let out = c.run_call(id).o[0].clone();
            let and = c.and(&x, &out);
            let product = c.mul(&and, &out);
            c.dot(&[product, and], &[x, out]);
        }
        c
    }
    #[test]
    fn each_clause_of_a_placement_refuses() {
        let mut sh = recorded();
        let goal = Goal { lu: (4, 4), ..Goal::default() };
        let (_, lay, good) = solve(&mut sh, &goal, None, &Memo::default()).unwrap();
        assert_eq!(valid(&sh, &lay, &good), Ok(()));
        assert_eq!(valid(&sh, &Layout { mu: 30, ..lay }, &good), Err("layout"));
        let (ands, end) = ((lay.nb << lay.lu) as u32, 1u32 << lay.m());
        let after = (lay.nb + lay.na) << lay.lu;
        type Change<'a> = &'a dyn Fn(&mut Placement);
        let cases: [(&str, Change); 16] = [
            ("counts", &|p| p.lin.push(0)),
            ("calls", &|p| p.call[1] = p.call[0]),
            ("calls", &|p| p.call[1] = ands),
            ("AND slots", &|p| p.and[1] = p.and[0]),
            ("AND slots", &|p| p.and[1] = 0),
            ("AND slots", &|p| p.and[1] = (ANDS * after) as u32),
            ("words", &|p| p.wire[4] = p.wire[0]),
            ("words", &|p| p.wire[0] = 0),
            ("elements", &|p| p.wire.swap(0, 1)),
            ("plain rows", &|p| p.row[1] = p.row[0]),
            ("plain rows", &|p| p.row[1] = 0),
            ("plain rows", &|p| p.row[1] = 16),
            ("plain rows", &|p| p.row[1] = end),
            ("groups", &|p| p.group[1] = p.group[0]),
            ("groups", &|p| p.group[1] = 1 << lay.mi),
            ("linear rows", &|p| p.lin[1] = p.lin[0]),
        ];
        for (clause, change) in cases {
            let mut p = good.clone();
            change(&mut p);
            assert_eq!(valid(&sh, &lay, &p), Err(clause))
        }
        let mut p = good.clone();
        p.lin[1] = end;
        assert_eq!(valid(&sh, &lay, &p), Err("linear rows"));
        sh.stmt_word(64, 0);
        assert_eq!(valid(&sh, &lay, &good), Err("statement"))
    }
    #[test]
    fn a_layout_without_room_gives_no_circuit() {
        let (goal, memo) = (Goal { lu: (4, 4), ..Goal::default() }, &mut Memo::default());
        let lay = place_fit(recorded(), &goal).lay;
        assert_eq!(place_with(recorded(), &goal, Some(lay), memo).map(|c| c.lay), Some(lay));
        assert!(place_with(recorded(), &goal, Some(Layout { na: 0, ..lay }), memo).is_none())
    }
}
