//! The recorder, which turns the ring check's equations into the rows and cells of the arithmetic table
//! (aggregate-inner-proof.md, section 6). Rec records each equation as a row with its cells; plan places the
//! rows and cells and builds the wirings gamma, beta and alpha; table lays out the clear items in CLEAR. The
//! equations run once, on a transcript of zeros, since a class's table does not depend on the values.

use super::ring_check;
use super::terms::Fv;
use super::terms::Term;
use super::terms::Two;
use super::terms::lift;
use super::terms::two;
use crate::det::HashMap;
use crate::det::HashSet;
use crate::lattice::fq::F;
use crate::lattice::fq::G;
use crate::lattice::fq::Q;
use crate::lattice::fq::pack;
use crate::outer::exponent;
use crate::outer::exponent::Class;
use crate::outer::exponent::DF;
use crate::outer::exponent::DFP;
use crate::outer::exponent::FW;
use crate::outer::exponent::LG;
use crate::outer::exponent::LIMB;
use crate::outer::exponent::LTW;
use crate::outer::exponent::NONE;
use crate::outer::exponent::TW;
use crate::outer::exponent::XTab;

/// First-fit packing of runs of rows or cells.
mod pack;
/// Where the rows and cells go, and the wirings.
mod plan;
/// What the equations may do with the recorder.
mod record;
/// The layout of CLEAR and the checks of a built table.
mod table;
pub use table::*;

const _: () = assert!(crate::lattice::fq::DF == DF && Q as u64 == exponent::Q);
/// The link block holds 2^(LINK_LC + 1) rows, or twice as many where the slots hold their own keys. Link row
/// l + 64 m stands for segment m of section 5's table.
pub(crate) const LINK_LC: usize = 10;

/// Where a value lives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Loc {
    /// A row, by the order of its making.
    Row(usize),
    /// A value of five words at this offset of CLEAR.
    Clear(usize),
    /// Half h of the CLEAR word at this offset: one limb, a scalar of the half's field.
    Field(usize, usize),
    /// The entry of EH for this key.
    Ehat(usize),
}
/// The base of a cell's slot.
#[derive(Clone, Copy, Debug, Hash)]
enum Base {
    /// Rt of a row.
    Rt(usize),
    /// B_v of a multiplier row, for v from 1 on.
    B(usize, usize),
}
/// The exponent of a cell's slot.
#[derive(Clone, Copy, Debug, Hash)]
enum Limb {
    /// Limb v of a value.
    Of(Loc, usize),
    /// Half h of a CLEAR word.
    Half(usize, usize),
}
/// A row of the table as it is made.
#[derive(Clone, Debug)]
struct Row {
    /// Its kind: ONE, plain, check or link.
    class: Class,
    /// The name of the innermost loop that made it. The plan reads a few of these names.
    site: Option<&'static str>,
    /// Its cells, which are consecutive.
    cells: std::ops::Range<u32>,
    /// For a link row, its kind of row and its index.
    link: Option<(u8, u32)>,
    /// Where a loop made it: the loop's run, the row's rank in its iteration and the iteration. None outside
    /// loops and for constants.
    key: Option<(u32, u32, u32)>,
}

/// A constant's name: its residues in both halves.
type Key = [[u32; DF]; 2];
fn key(k: Two) -> Key {
    k.map(|f| f.0)
}

/// The recording of the equations. Row 0 is ONE.
pub struct Rec {
    /// Where each numbered value lives.
    loc: Vec<Loc>,
    /// The words of CLEAR in use.
    nclear: usize,
    /// The row of each constant that has one.
    consts: HashMap<Key, usize>,
    /// The rows, in the order of their making.
    rows: Vec<Row>,
    /// Every cell's slots in a row: cell c is slots[cell_at[c]..cell_at[c + 1]].
    slots: Vec<(Base, Limb)>,
    cell_at: Vec<u32>,
    /// The names of the loops that are running, innermost last.
    sites: Vec<&'static str>,
    /// The entries of EH in use.
    nkeys: usize,
    /// Whether a row, by the order of its making, is a product's multiplier.
    mults: Vec<bool>,
    /// The row of the constant 2^23, which a challenge's high half-words take.
    high_shift: Option<usize>,
    /// The offset in CLEAR of each constant's words, after the clear items.
    kclear: HashMap<Key, usize>,
    /// The loop that is running: its run, the iteration and the rank of the next row.
    cur: Option<(u32, u32, u32)>,
    /// The iterations of each run of a loop.
    inv_n: Vec<u32>,
    /// Whether a constant's row is being made; such rows take no loop key.
    in_konst: bool,
}

impl Rec {
    /// A recorder whose CLEAR starts with this many words of clear items.
    pub fn new(nclear: usize) -> Self {
        let mut r = Self {
            loc: vec![],
            nclear,
            consts: HashMap::default(),
            rows: vec![],
            slots: vec![],
            cell_at: vec![0],
            sites: vec![],
            nkeys: 0,
            mults: vec![],
            high_shift: None,
            kclear: HashMap::default(),
            cur: None,
            inv_n: vec![],
            in_konst: false,
        };
        r.rows.push(Row { class: Class::One, site: None, cells: 0..0, link: None, key: None });
        r.consts.insert(key(lift(F::ONE)), 0);
        r
    }
    /// The link's form that the rows show: a block WA marks the slots that hold their own keys.
    fn form(&self) -> super::link::Form {
        use super::link::Form;
        if self.rows.iter().any(|r| r.site == Some("wa")) { Form::Any } else { Form::Registered }
    }
    /// The offset of a constant's five words in CLEAR, which are appended at its first use at a multiple of
    /// eight.
    fn konst_clear(&mut self, k: Two) -> usize {
        if let Some(&c) = self.kclear.get(&key(k)) {
            return c;
        }
        let c = self.nclear.next_multiple_of(TW);
        self.nclear = c + FW;
        self.kclear.insert(key(k), c);
        c
    }
    fn mark_mult(&mut self, a: usize) {
        if self.mults.len() <= a {
            self.mults.resize(a + 1, false)
        }
        self.mults[a] = true;
    }
    /// The words of the constants in a half, with their offsets in CLEAR, in order.
    pub fn konsts(&self, half: usize) -> Vec<(usize, u64)> {
        let words = |(k, &o): (&Key, &usize)| (o..).zip(pack(&[G(k[half])]));
        let mut v: Vec<(usize, u64)> = self.kclear.iter().flat_map(words).collect();
        v.sort_unstable();
        v
    }
    /// Whether row r is a multiplier.
    fn is_mult(&self, r: usize) -> bool {
        self.mults.get(r).copied().unwrap_or(false)
    }
    /// The cells made so far.
    fn ncells(&self) -> usize {
        self.cell_at.len() - 1
    }
    /// The slots of cell c.
    fn cell_slots(&self, c: usize) -> &[(Base, Limb)] {
        &self.slots[self.cell_at[c] as usize..self.cell_at[c + 1] as usize]
    }
    /// The cells of row r.
    fn row_cells(&self, r: usize) -> std::ops::Range<usize> {
        self.rows[r].cells.start as usize..self.rows[r].cells.end as usize
    }
    /// Numbers a value that lives at l.
    fn id(&mut self, l: Loc) -> Fv {
        self.loc.push(l);
        Fv::At(self.loc.len() as u32 - 1)
    }
    /// The row of a constant, ONE times its clear words, made at its first use.
    fn konst_row(&mut self, f: Two) -> usize {
        if let Some(&r) = self.consts.get(&key(f)) {
            return r;
        }
        let c = self.konst_clear(f);
        let was = std::mem::replace(&mut self.in_konst, true);
        let r = self.emit(Class::Plain, &[(0, Loc::Clear(c))], &[]);
        self.in_konst = was;
        self.consts.insert(key(f), r);
        r
    }
    /// Where a value lives; a constant gets its row.
    fn at(&mut self, v: &Fv) -> Loc {
        match *v {
            Fv::At(n) => self.loc[n as usize],
            Fv::Konst(k) => Loc::Row(self.konst_row(lift(k))),
        }
    }
    /// A row of product cells, (multiplier row, value), and of scalar slots, (row, scalar), nine to a cell.
    /// It returns the row's index.
    fn emit(&mut self, class: Class, prods: &[(usize, Loc)], scal: &[(usize, Loc)]) -> usize {
        let first = self.ncells() as u32;
        for &(a, b) in prods {
            self.product_cell(a, |v| Limb::Of(b, v))
        }
        for ch in scal.chunks(DF) {
            self.slots.extend(ch.iter().map(|&(a, s)| (Base::Rt(a), Limb::Of(s, 0))));
            self.cell_at.push(self.slots.len() as u32);
        }
        self.close_row(class, first)
    }
    /// A cell that multiplies row a by the value whose limbs limb gives.
    fn product_cell(&mut self, a: usize, limb: impl Fn(usize) -> Limb) {
        self.mark_mult(a);
        self.slots.extend((0..DF).map(|v| (if v == 0 { Base::Rt(a) } else { Base::B(a, v) }, limb(v))));
        self.cell_at.push(self.slots.len() as u32);
    }
    /// The row of the cells from first on.
    fn close_row(&mut self, class: Class, first: u32) -> usize {
        let cells = first..self.ncells() as u32;
        assert!(cells.len() <= 1 << LG, "a row of more than 2^LG cells");
        let (key, site) = (self.next_key(), self.sites.last().copied());
        self.rows.push(Row { class, site, cells, link: None, key });
        self.rows.len() - 1
    }
    /// The loop key of the row being made, and one more rank in the iteration.
    fn next_key(&mut self) -> Option<(u32, u32, u32)> {
        if self.in_konst {
            return None;
        }
        let (inv, it, ord) = self.cur.as_mut().map(|c| {
            let o = c.2;
            c.2 += 1;
            (c.0, c.1, o)
        })?;
        Some((inv, ord, it))
    }
    /// A row or a check from its terms. A term with a row on one side and a limb on the other is a scalar
    /// slot; any other term is a product cell, whose multiplier is a row. A row that would have more than
    /// 2^LG cells puts its first cells in a row of their own.
    fn record(&mut self, class: Class, terms: &[Term]) -> usize {
        let (mut prods, mut scal) = (vec![], vec![]);
        for t in terms {
            let t = match *t {
                Term::Scal(k, b) => Term::Two(lift(k), b),
                t => t,
            };
            let scalar = |k: &Two| k.iter().all(|f| f.0[1..].iter().all(|x| *x == 0));
            let (a, b, lane) = match t {
                Term::Prod(a, b) => (self.at(&a), self.at(&b), false),
                // A scalar constant times a row is a scalar slot on the constant's words, and needs no row
                // for the constant.
                Term::Two(k, b) if scalar(&k) && matches!(self.at(&b), Loc::Row(_)) => {
                    let c = self.konst_clear(k);
                    (self.at(&b), Loc::Field(c, 0), false)
                }
                Term::Two(k, b) => (Loc::Row(self.konst_row(k)), self.at(&b), false),
                Term::Lane(a, b) => (self.at(&a), self.at(&b), true),
                Term::Scal(..) => unreachable!("lifted above"),
            };
            match (a, b) {
                (Loc::Row(a), Loc::Field(..)) => scal.push((a, b)),
                (Loc::Field(..), Loc::Row(r)) => scal.push((r, a)),
                (Loc::Row(a), Loc::Clear(_)) if lane => scal.push((a, b)),
                (Loc::Row(a), _) => {
                    assert!(!lane, "Term::Lane takes a clear field or clear word as its scalar");
                    prods.push((a, b))
                }
                (_, Loc::Row(r)) if !lane => prods.push((r, a)),
                _ => panic!("a product's multiplier must be a row or a constant: {a:?} x {b:?}"),
            }
        }
        let cap = 1 << LG;
        // More than 2^LG cells: a new row takes the first part, and this row multiplies it by ONE.
        while prods.len() + scal.len().div_ceil(DF) > cap {
            let np = prods.len().min(cap);
            let ns = (cap - np) * DF;
            let (p, s): (Vec<_>, Vec<_>) =
                (prods.drain(..np).collect(), scal.drain(..ns.min(scal.len())).collect());
            let r = self.emit(Class::Plain, &p, &s);
            prods.insert(0, (0, Loc::Row(r)));
        }
        self.emit(class, &prods, &scal)
    }
}
