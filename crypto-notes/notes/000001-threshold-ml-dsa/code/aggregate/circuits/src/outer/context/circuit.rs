//! A circuit once it is placed: its matrices, its placement and the loops that made it.
use super::super::layout::Layout;
use super::*;

/// Sparse rows: row `i` is `ent[ptr[i]..ptr[i + 1]]`.
#[derive(Clone, Debug, PartialEq)]
pub struct Csr<I> {
    /// Where each row starts, and the end.
    pub ptr: Vec<u32>,
    /// The entries: a column and a value.
    pub ent: Vec<(I, E)>,
}
impl<I: Copy> Csr<I> {
    /// No rows.
    pub fn new() -> Self {
        Self { ptr: vec![0], ent: Vec::new() }
    }
    /// Appends a row.
    pub fn push(&mut self, r: &[(I, E)]) {
        self.ent.extend_from_slice(r);
        self.ptr.push(self.ent.len() as u32)
    }
    /// The number of rows.
    pub fn rows(&self) -> usize {
        self.ptr.len() - 1
    }
    /// Row `i`.
    pub fn row(&self, i: usize) -> &[(I, E)] {
        &self.ent[self.ptr[i] as usize..self.ptr[i + 1] as usize]
    }
}
impl<I: Copy> Default for Csr<I> {
    fn default() -> Self {
        Self::new()
    }
}

/// Counts of what was recorded up to a point.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Mark {
    /// Free words and elements, one each.
    pub wires: u32,
    /// Calls that ran.
    pub calls: u32,
    /// AND slots.
    pub ands: u32,
    /// Rows.
    pub rows: u32,
    /// Groups.
    pub groups: u32,
    /// Linear rows.
    pub lins: u32,
}
/// An event of the named loops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ev {
    /// A loop starts: its name and its number of iterations.
    Enter(&'static str, u32),
    /// An iteration starts.
    Iter(u32, Mark),
    /// The loop ends.
    Leave(Mark),
}

/// What a circuit allocates.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Calls.
    pub calls: usize,
    /// AND slots.
    pub ands: usize,
    /// Free words, the limbs of elements among them.
    pub words: usize,
    /// Free elements.
    pub ewires: usize,
    /// Rows.
    pub rows: usize,
    /// Groups.
    pub groups: usize,
    /// Linear rows.
    pub lins: usize,
    /// Words of the statement.
    pub stmt: usize,
    /// Entries of the four matrices.
    pub nonzeros: usize,
}

/// Where each recorded item sits, in the order of recording.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Placement {
    /// The logical address of each free word.
    pub wire: Vec<u32>,
    /// The instance of each call, in the order in which the calls ran.
    pub call: Vec<u32>,
    /// For each AND, eight times its instance plus its slot.
    pub and: Vec<u32>,
    /// The address of each row.
    pub row: Vec<u32>,
    /// The row instance of each group.
    pub group: Vec<u32>,
    /// The address of each linear row.
    pub lin: Vec<u32>,
    /// For each of the six kinds of item, the number of the array of the placement that holds it.
    pub tags: [Vec<u32>; 6],
}

/// A table of four matrices, with what a prover needs to fill its witness.
#[derive(Clone, Debug, PartialEq)]
pub struct Circuit {
    /// The layout.
    pub lay: Layout,
    /// `M_0` to `M_3`: rows by address, columns by logical address.
    pub mats: [Csr<u32>; 4],
    /// The placement.
    pub place: Placement,
    /// The calls in the order in which they run, each by the number under which it was opened.
    pub run_order: Vec<u32>,
    /// What the circuit allocates.
    pub counts: Counts,
    /// The named loops.
    pub sites: Vec<Ev>,
    /// The middle proofs that it verifies. Inner proofs are not among them.
    pub children: Vec<Child>,
    /// The number of claims of each fold.
    pub folds: Vec<usize>,
    pub(crate) fold_notes: Vec<Fold>,
    pub(crate) checks: usize,
    /// The plan of a witness run.
    pub plan: Plan,
}
impl Circuit {
    /// Matrices alone: a fixed table, with no witness.
    pub fn bare(lay: Layout, mats: [Csr<u32>; 4]) -> Self {
        Self {
            lay,
            mats,
            place: Placement::default(),
            run_order: Vec::new(),
            counts: Counts::default(),
            sites: Vec::new(),
            children: Vec::new(),
            folds: Vec::new(),
            fold_notes: Vec::new(),
            checks: 0,
            plan: Plan::default(),
        }
    }
}
