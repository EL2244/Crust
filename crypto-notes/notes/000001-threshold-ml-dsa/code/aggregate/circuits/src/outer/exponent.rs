//! The arithmetic table of the inner proof (aggregate-inner-proof.md section 6): its constants and the table
//! XTab that fixes its rows, cells and wirings. A row rho holds tau (the limbs of its TAU entry) and k (the
//! fields of its KP entry), standing for V = tau + q k in Z^9, and states LT(rho) = Rt(rho) Rk(rho) in the
//! exponent, where LT is the product of the row's cells. A cell is a product of up to 16 powers
//! `V1[beta]`^limb(alpha), a limb being the low 23 bits of a half-word of the table.
/// The level of the cells (round R3 of section 6).
pub mod cell;

/// An empty entry of a wiring.
pub const NONE: u32 = u32::MAX;
/// The prime q of ML-DSA.
pub const Q: u64 = 8380417;
/// The limbs of a row: V has nine coordinates.
pub const DF: usize = 9;
/// The square that the exponent of the tenth coordinate folds back to: zb(v, u) = eta_(u+v-9)^2 when u + v >=
/// 9.
pub const CF: u64 = 2;
/// The log of the slots of a cell.
pub const LDFP: usize = 4;
/// The slots of a cell: 16.
pub const DFP: usize = 1 << LDFP;
/// The words of a TAU entry that hold its nine limbs of 32 bits.
pub const FW: usize = DF.div_ceil(2);
/// The log of the words of an entry.
pub const LTW: usize = 3;
/// The words of an entry: 8.
pub const TW: usize = 1 << LTW;
/// The bits of a field of a KP entry at up to 2^10 keys.
pub const KB: usize = 36;
/// The stride of the fields of a KP entry: field i lies at bits 40 i to 40 i + KB.
pub const KS: usize = 40;
/// The bits of a field of a KP entry in a class of this many keys. An honest row LS sums 4 N products of a
/// value below q and one below its half's prime, so k stays below 4 N q: one more bit at 2^12 keys. A row LA
/// (no keys) sums 6 (N - 16) products below q^2, so k stays below 6,048 q and fits KB up to 2^10 slots.
pub const fn kb(nkeys: usize) -> usize {
    if nkeys > 1 << 10 { KB + 1 } else { KB }
}
const _: () = assert!(KB < KS && KS * DF <= 64 * TW && KS.is_multiple_of(4));
/// The bits of a limb and of tau.
pub const LIMB: usize = 23;
/// The log of the cells of a row: 32.
pub const LG: usize = 5;

/// The kind of a row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// A row whose V is the sum of its cells' vectors, or zero.
    Plain,
    /// A row of CK, whose tau is zero, so that its sum vanishes modulo q.
    Check,
    /// A link row (section 7).
    Link,
    /// The row ONE, with V = (1, 0, ...).
    One,
}

/// A half-word of the table: twice the word's address, plus 1 for its upper 32 bits.
pub type Half = u32;

/// The arithmetic table of one class: its dimensions, regions, blocks and wirings. The rows' words are the
/// only part that depends on the signatures.
#[derive(Clone, Debug, Default)]
pub struct XTab {
    /// The log of the rows.
    pub lr: usize,
    /// The log of the block of rows whose bases B_v enter V1.
    pub lm: usize,
    /// The first row of that block.
    pub mult: usize,
    /// The log of the cells.
    pub lc: usize,
    /// The log of the words of a half: four regions of 2^le entries of TW words.
    pub l3: usize,
    /// The log of the entries of a region.
    pub le: usize,
    /// The first word of region KP.
    pub kp: usize,
    /// The first word of region EH.
    pub ehat: usize,
    /// The first word of region CLEAR.
    pub clear: usize,
    /// The words of CLEAR in use.
    pub nclear: usize,
    /// The keys of the class.
    pub nkeys: usize,
    /// The words of both halves, half 0 first.
    pub words: Vec<u64>,
    /// The cells of each row: `gamma[32 rho + i]`.
    pub gamma: std::sync::Arc<Vec<u32>>,
    /// The base of each slot, as an index of V1: `beta[16 c + j]`.
    pub beta: std::sync::Arc<Vec<u32>>,
    /// The limb of each slot, as a half-word: `alpha[16 c + j]`.
    pub alpha: std::sync::Arc<Vec<u32>>,
    /// The log of the rows of the link block, which starts at row 0.
    pub lk: usize,
    /// The block WE (first row, log of its length).
    pub we: (usize, usize),
    /// The block WK.
    pub wk: (usize, usize),
    /// The block CK.
    pub ck: (usize, usize),
    /// The block MC, which holds every row with more than one cell.
    pub mc: (usize, usize),
    /// The first cell of WE's rows, one cell a row.
    pub wec: usize,
    /// The first cell of WK's rows if WK lies outside MC, and 0 otherwise.
    pub wkc: usize,
    /// The block WA of the form for any keys, in WE's form; (0, 0) in every other class.
    pub wa: (usize, usize),
    /// The first cell of WA's rows.
    pub wac: usize,
    /// The row ONE.
    pub one: usize,
    /// The link rows: list, index in the list and row.
    pub link_at: Vec<(u8, u32, u32)>,
    /// The kind of each row.
    pub class: Vec<Class>,
}
/// The region TAU; the regions of a half are TAU, KP, EH and CLEAR, in this order.
pub const R_TAU: usize = 0;
/// The region KP.
pub const R_KP: usize = 1;
/// The region EH.
pub const R_EHAT: usize = 2;
/// The region CLEAR.
pub const R_CLEAR: usize = 3;
impl XTab {
    /// The rows.
    pub fn rows(&self) -> usize {
        1 << self.lr
    }
    /// The words of one half.
    pub fn half(&self, pi: usize) -> &[u64] {
        &self.words[pi << self.l3..(pi + 1) << self.l3]
    }
    /// The first word of region r.
    pub fn region(&self, r: usize) -> usize {
        r * (TW << self.le)
    }
    /// The limb at a half-word: its low 23 bits.
    pub fn limb(&self, h: Half) -> u64 {
        (self.words[h as usize / 2] >> (32 * (h as usize % 2))) & ((1 << LIMB) - 1)
    }
    /// The index of V1 that holds B_v(mult + m).
    pub fn v1_b(&self, m: usize, v: usize) -> u32 {
        assert!((1..DF).contains(&v) && m < 1 << self.lm);
        (m + (1 << self.lm) * (2 * (self.rows() >> self.lm) + v - 1)) as u32
    }
    /// The log of the length of V1.
    pub fn lv1(&self) -> usize {
        self.lm + (2 * (self.rows() >> self.lm) + DF - 1).next_power_of_two().trailing_zeros() as usize
    }
}
/// Writes the w-bit value v at bit b of the words, which must be zero there.
pub fn set_bits(ws: &mut [u64], b: usize, w: usize, v: u64) {
    assert!(w == 64 || v >> w == 0);
    let (i, o) = (b / 64, b % 64);
    ws[i] |= v << o;
    if o + w > 64 {
        ws[i + 1] |= v >> (64 - o)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bits_cross_words() {
        let mut ws = [0u64; 2];
        set_bits(&mut ws, 60, 8, 0xab);
        assert_eq!(ws, [0xb << 60, 0xa]);
    }
}
