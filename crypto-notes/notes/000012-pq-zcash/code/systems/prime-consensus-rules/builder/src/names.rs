//! Sections 1 to 3, outside the circuits: routes, keys and notes, names of sets, anchors and headers.

use prime_rows::field::kmul;
pub use prime_rows::gadgets::{
    chunk, depth, em, hd, hroot, hw, hx, levels, member, nw, sorted, Dg, Hd, Mem, Up, ACT, ACTS, AUTHS, BUN, CH, CLEAR, DL,
    ELAST, LIVE, MAXV, OUH, RANGE, SECRET, SEG, SPH, STAMP, TG, WD, Z,
};

/// The kind of a list of anchors.
pub const ANC: u64 = 3;

/// Header types of the variant's own objects, numbered as in the Lean model.
pub const STRETCH: u64 = 1;
pub const HEAP: u64 = 2;
pub const ROUTED: u64 = 3;
pub const HALVES: u64 = 4;
pub const BANK: u64 = 5;
pub const PAIR: u64 = 6;
pub const TREE: u64 = 7;
/// The four cursor types.
pub const BAG: u64 = 19;
pub const FLAT: u64 = 20;
pub const BINDCUR: u64 = 21;
pub const JOINCUR: u64 = 22;

/// Deepest nesting of joins.
pub const DJ: usize = 20;
/// Levels that one TreeDown descends.
pub const LV: usize = 4;
/// A bank has 2^CB cells, and a cell 2^CD chunks.
pub const CB: usize = 8;
pub const CD: usize = 2;
/// Words in a cell.
pub const CELL: usize = CH << CD;
/// Most halvings.
pub const DEEPEST: u64 = 32;
/// Longest path that RangeOpen follows.
pub const RANGE_PATH: usize = 40;

/// The four multipliers that give a route as a sum of products in GF(2^64).
///
/// A word is read as an element of GF(2^256) = K[z] / (z^4 + z^2 + X z + X^3), limb i being the coefficient of z^i,
/// over K = GF(2^64). The low limb of R x is then the sum of m_i x_i, with m_i the low limb of R z^i.
pub fn multipliers(r: &Dg) -> Dg {
    [r[0], kmul(8, r[3]), kmul(8, r[2]), kmul(8, r[1] ^ r[3])]
}

/// The route of x under the routing word r: the low 64 bits of their product in GF(2^256).
pub fn route(r: &Dg, x: &Dg) -> u64 {
    multipliers(r).iter().zip(x).fold(0, |s, (m, y)| s ^ kmul(*m, *y))
}

/// Bits from..from + n of a route, as a number.
pub fn spell(y: u64, from: u64, n: u64) -> u64 {
    y >> from & ((1 << n) - 1)
}

/// A list: its places, zeros included, and its depth.
#[derive(Clone, Default, Debug, PartialEq)]
pub struct List {
    pub words: Vec<Dg>,
    pub depth: usize,
}

impl List {
    /// The words in the order given, at the least depth.
    pub fn new(words: Vec<Dg>) -> List {
        List { depth: depth(words.len()), words }
    }
    /// The canonical list of these words.
    pub fn canonical(words: Vec<Dg>) -> List {
        List::new(sorted(words))
    }
    pub fn root(&self) -> Dg {
        levels(&self.words, self.depth)[self.depth][0]
    }
    pub fn name(&self, kind: u64) -> Dg {
        hx("list", &[&[kind, self.depth as u64, 0, 0], &self.root()])
    }
    pub fn members(&self) -> Vec<Dg> {
        self.words.iter().filter(|x| **x != Z).copied().collect()
    }
    /// The path to x, if the list holds it.
    pub fn path(&self, x: &Dg) -> Option<Mem> {
        let at = self.words.iter().position(|y| y == x)?;
        Some(member(&self.words, self.depth, at))
    }
}

/// The name of the empty list of a kind.
pub fn eps(kind: u64) -> Dg {
    List::default().name(kind)
}

/// The name of the canonical list of these words.
pub fn canonical(kind: u64, words: &[Dg]) -> Dg {
    List::canonical(words.to_vec()).name(kind)
}

/// The opening of a name: a list, or a join of two names.
#[derive(Clone, Debug)]
pub enum Set {
    List(List),
    Join(Box<Set>, Box<Set>),
}

impl Set {
    pub fn join(a: &Set, b: &Set) -> Set {
        Set::Join(Box::new(a.clone()), Box::new(b.clone()))
    }
    pub fn name(&self, kind: u64) -> Dg {
        match self {
            Set::List(l) => l.name(kind),
            Set::Join(a, b) => hx("jn", &[&a.name(kind), &b.name(kind)]),
        }
    }
    pub fn members(&self) -> Vec<Dg> {
        match self {
            Set::List(l) => l.members(),
            Set::Join(a, b) => [a.members(), b.members()].concat(),
        }
    }
    /// The path to x through a list and then through the joins.
    pub fn path(&self, kind: u64, x: &Dg) -> Option<Mem> {
        match self {
            Set::List(l) => l.path(x),
            Set::Join(a, b) => {
                let (mut p, step) = match a.path(kind, x) {
                    Some(p) => (p, (0, b.name(kind))),
                    None => (b.path(kind, x)?, (1, a.name(kind))),
                };
                p.jn.push(step);
                Some(p)
            }
        }
    }
}

/// All levels of a binary tree under a tag, leaves first.
pub fn tree(tag: &str, leaves: Vec<Dg>) -> Vec<Vec<Dg>> {
    let mut v = vec![leaves];
    while v.last().unwrap().len() > 1 {
        let up = v.last().unwrap().chunks(2).map(|p| hx(tag, &[&p[0], &p[1]])).collect();
        v.push(up);
    }
    v
}

/// Side bits and siblings from leaf i up.
pub fn siblings(levels: &[Vec<Dg>], i: usize) -> Up {
    (0..levels.len() - 1).map(|h| ((i >> h & 1) as u64, levels[h][i >> h ^ 1])).collect()
}

/// A bank: 256 cells of at most 64 words.
#[derive(Clone, Default, Debug)]
pub struct Cells(pub Vec<Vec<Dg>>);

impl Cells {
    /// Puts each word into the cell that its route selects. None if a cell overflows.
    pub fn sort(r: &Dg, depth: u64, words: &[Dg]) -> Option<Cells> {
        let mut cells = vec![vec![]; 1 << CB];
        for x in words {
            cells[spell(route(r, x), depth, CB as u64) as usize].push(*x);
        }
        cells.iter().all(|c| c.len() <= CELL).then_some(Cells(cells))
    }
    pub fn cell(&self, j: usize) -> &[Dg] {
        self.0.get(j).map_or(&[], |c| c)
    }
    pub fn levels(&self) -> Vec<Vec<Dg>> {
        tree("bn", (0..1 << CB).map(|j| levels(self.cell(j), CD)[CD][0]).collect())
    }
    pub fn name(&self) -> Dg {
        self.levels()[CB][0]
    }
}

/// A cell opened whole, and the path from it to the bank's name.
#[derive(Clone, Default, Debug)]
pub struct Cell {
    pub words: Vec<Dg>,
    pub up: Up,
}

/// A bank with its tree, ready to give paths.
#[derive(Clone)]
pub struct OpenBank {
    pub header: Hd,
    pub cells: Cells,
    levels: Vec<Vec<Dg>>,
}

impl OpenBank {
    pub fn new(header: Hd, cells: Cells) -> OpenBank {
        OpenBank { header, levels: cells.levels(), cells }
    }
    /// The number of the cell that the route of x selects.
    pub fn place(&self, x: &Dg) -> usize {
        spell(route(&hw(&self.header, 2), x), self.header[2], CB as u64) as usize
    }
    pub fn cell(&self, j: usize) -> Cell {
        Cell { words: self.cells.cell(j).to_vec(), up: siblings(&self.levels, j) }
    }
    /// The path to x: chunk, two levels of the cell in "up", eight of the bank in "jn".
    pub fn path(&self, x: &Dg) -> Option<Mem> {
        let j = self.place(x);
        let at = self.cells.cell(j).iter().position(|y| y == x)?;
        Some(Mem { jn: siblings(&self.levels, j), ..member(self.cells.cell(j), CD, at) })
    }
}

/// The leaf of a bank in a tree of banks.
pub fn bank_leaf(h: &Hd) -> Dg {
    hx("bk", &[&[h[1], h[2], h[3], 0], &h[4..20]])
}

/// The tag under which a Range hashes a header of this type.
pub fn range_tag(ty: u64) -> &'static str {
    match ty {
        TREE => "rlt",
        STRETCH => "rlh",
        _ => "rl",
    }
}

pub fn range_leaf(h: &Hd) -> Dg {
    hx(range_tag(h[0]), &[h])
}

/// The anchor after a stamp with the list n.
pub fn tick(a: &Dg, e: u64, n: &Dg) -> Dg {
    hx("st", &[a, &nw(e), n])
}

/// The first anchor of epoch e, from the last one of the epoch before.
pub fn entry(last: &Dg, e: u64) -> Dg {
    hx("ep", &[last, &nw(e)])
}

/// The chain s extended by a list of words.
pub fn extend(s: Dg, words: &[Dg]) -> Dg {
    words.iter().fold(s, |s, x| hx("sq", &[&s, x]))
}

/// The chain s(e; words).
pub fn sequence(e: u64, words: &[Dg]) -> Dg {
    extend(hx("s0", &[&nw(e)]), words)
}

/// What opens a note: keys, randomness, value and the epoch of its publication.
#[derive(Clone, Default, Debug)]
pub struct Note {
    pub ak: Dg,
    pub nk: Dg,
    pub rcm: Dg,
    pub psi: Dg,
    pub v: u64,
    pub e0: u64,
}

impl Note {
    pub fn pk(&self) -> Dg {
        hx("pk", &[&self.ak, &self.nk])
    }
    pub fn cm(&self) -> Dg {
        hx("cm", &[&self.rcm, &self.pk(), &nw(self.v), &self.psi])
    }
    pub fn nid(&self) -> Dg {
        hx("nid", &[&self.cm(), &nw(self.e0)])
    }
    pub fn mk(&self) -> Dg {
        hx("mk", &[&self.rcm, &self.nk, &self.nid()])
    }
    pub fn nf(&self, e: u64) -> Dg {
        hx("nf", &[&self.mk(), &nw(e)])
    }
    /// The commitment alpha to a spend of the note.
    pub fn alpha(&self, theta: &Dg) -> Dg {
        hx("sp", &[theta, &self.nid()])
    }
    pub fn secret(&self) -> Hd {
        hd(SECRET, [self.e0, self.v, 0], [self.nid(), self.cm(), self.pk(), self.mk(), Z])
    }
}

/// The witness of an output.
#[derive(Clone, Default, Debug)]
pub struct Output {
    pub theta: Dg,
    pub rcm: Dg,
    pub pk: Dg,
    pub v: u64,
    pub au: Dg,
}

impl Output {
    pub fn alpha(&self) -> Dg {
        hx("ou", &[&self.theta, &self.rcm, &self.pk, &nw(self.v)])
    }
    pub fn rk(&self) -> Dg {
        hx("rk", &[&self.alpha(), &self.au])
    }
    /// The commitment and the pad.
    pub fn pair(&self) -> [Dg; 2] {
        ["cm", "pad"].map(|t| hx(t, &[&self.rcm, &self.pk, &nw(self.v), &self.rk()]))
    }
}

/// The witness of the fee. vbal is in two's complement.
#[derive(Clone, Default, Debug)]
pub struct Fee {
    pub pk: Dg,
    pub rcm: Dg,
    pub au: Dg,
    pub feemax: u64,
    pub fee: u64,
    pub vbal: u64,
    pub e: u64,
}

impl Fee {
    /// The word that the fee-cap word opens to, beside au.
    pub fn cap(&self) -> Dg {
        hx("fm", &[&nw(self.feemax), &hx("fb", &[&self.pk, &self.rcm])])
    }
    pub fn fcw(&self) -> Dg {
        hx("fcw", &[&self.cap(), &self.au])
    }
    /// The randomness of the fee change.
    pub fn change_rcm(&self) -> Dg {
        hx("cg", &[&self.rcm, &nw(self.e)])
    }
    pub fn change(&self) -> Dg {
        hx("cm", &[&self.change_rcm(), &self.pk, &nw(self.feemax.wrapping_sub(self.fee)), &self.fcw()])
    }
    pub fn root(&self) -> Dg {
        fee_root(&self.fcw(), self.fee, &self.change(), self.vbal, self.e)
    }
}

/// The root d of an action, with the pair in ascending order.
pub fn action_root(rk: &Dg, pair: &[Dg; 2]) -> Dg {
    hx("dg", &[rk, &sorted(pair.to_vec()).concat()])
}

pub fn fee_root(fcw: &Dg, fee: u64, change: &Dg, vbal: u64, e: u64) -> Dg {
    hx("fee", &[fcw, &nw(fee), change, &nw(vbal), &nw(e)])
}
