//! The level of the cells (round R3 of aggregate-inner-proof.md section 6): the constants and the data that
//! its prover and its verifier share. A cell c has 16 slots. Slot s holds a base B, given as u = B + 1 (zero
//! for an empty slot), and a limb. The cell's value is the product over its slots of B^limb. From a claim on
//! the cells' products the level reduces to a claim on the bases and one on the half-words of the table. A
//! slot is x = c + 2^lc s (the cell low).
/// An empty slot.
pub const NONE: u32 = u32::MAX;
/// The log of the slots of a cell.
pub const CLS: usize = 4;
/// The slots of a cell.
pub const CSLOTS: usize = 1 << CLS;
/// The bits of a limb.
pub const KB: usize = 23;
/// The bits of a half-word: the columns of the tree of products.
pub const KCOL: usize = 32;
/// The bits of a half-word that carry weight.
pub const MASK: u32 = (1 << KB) - 1;
/// The arities of the tree of products, from its root (section 6, R3).
pub const ARITY: [usize; 5] = [2, 4, 4, 4, 4];

/// A claim on a wiring at (row, column).
#[derive(Clone, Debug)]
pub struct Wire<V> {
    /// The row point.
    pub row: Vec<V>,
    /// The column point.
    pub col: Vec<V>,
    /// The claimed value.
    pub val: V,
}
/// What the level leaves.
#[derive(Clone, Debug)]
pub struct CellOut<V> {
    /// The bases plus one at xp: v = sum_x eq(xp, x) u(x).
    pub v: V,
    /// The point of the bases.
    pub xp: Vec<V>,
    /// The claim on the wiring alpha.
    pub alpha: Wire<V>,
    /// The word point of the claim on the table's bits.
    pub c3_pt: Vec<V>,
    /// The 64 bit values at that point: `bits[l]` = sum_w eq(c3_pt, w) bit l of word w.
    pub c3_bits: Vec<V>,
}
