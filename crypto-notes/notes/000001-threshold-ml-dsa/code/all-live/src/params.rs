//! The rows of parameters, and the lengths that a row fixes. The format is that of ML-DSA-65.
use crate::tables;

/// Polynomials in the first part of a vector, which the matrix multiplies.
pub(crate) const L: usize = 5;
/// Polynomials in the second part.
pub(crate) const K: usize = 6;
/// Nonzero coefficients of a challenge.
pub(crate) const TAU: i64 = 49;
/// Bytes of a commitment hash.
pub const HASH: usize = 48;
/// The bound of the filter on challenges.
pub(crate) const FILTER: i64 = 1250;
/// The part of a nonce's variance that the test of a piece leaves to the pad, 2 * 1183^2.
pub(crate) const RESERVE: u64 = 2_798_978;
/// The denominator of the bound B on a shift.
pub(crate) const DENOMINATOR: i64 = 10_000;
/// Bytes of a packed piece, at four bits a coefficient.
pub(crate) const PIECE: usize = 128 * (L + K);
/// Bytes of a response, at 23 bits a coefficient.
pub(crate) const RESPONSE: usize = 736 * L;
/// The most attempts of one session that a party answers.
pub(crate) const ANSWERS: usize = 2;

/// How the dealer draws the pieces.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pieces {
    /// Short pieces, whose second part is sparse. N - T + 1 of them sum to a secret of an MLWE instance of its own.
    Narrow,
    /// For each coefficient, T parties draw as FIPS 204 draws a secret key, and the others hold zero. So any N - T + 1
    /// pieces hold a whole secret of ML-DSA-65.
    Stock,
}

/// The parameters of one kind of pieces at one size.
#[derive(Clone)]
pub struct Row {
    pub(crate) kind: Pieces,
    pub(crate) t: u16,
    pub(crate) n: u16,
    /// The weights of the fair signs whose sum is twice a coefficient of a narrow first part.
    pub(crate) weights: [i32; 5],
    /// 128 times the chance that a coefficient of a narrow second part is not zero.
    pub(crate) dense: i32,
    /// V, the variance of a nonce's second part. The first has 32 V.
    pub(crate) variance: u64,
    /// 10,000 B.
    pub(crate) bound: u64,
    /// The bits of a coefficient of a commitment that travel.
    pub(crate) bits: u32,
    /// The deviation of what the summed commitment hides, which steering reads.
    pub(crate) hidden: u64,
    /// The attempts of a session.
    pub(crate) attempts: usize,
    /// Cells of the table in one unit of the score.
    pub(crate) cells: u64,
    /// 2^63 times the chance to accept: below -10, in each cell, and from 10 on.
    pub(crate) table: Vec<u64>,
}

/// T, N, V, 10,000 B, bits, hidden, attempts, cells, then the weights and the density of narrow pieces.
#[rustfmt::skip]
const NARROW: [[u64; 14]; 5] = [
    [5, 9, 51_101_654, 393, 10, 22_589, 8, 20, 1, 2, 5, 0, 0, 64],
    [7, 10, 48_613_225, 443, 10, 23_283, 17, 20, 1, 2, 2, 3, 6, 64],
    [11, 15, 36_278_017, 453, 11, 23_773, 63, 20, 1, 1, 4, 4, 0, 54],
    [13, 19, 29_393_764, 443, 11, 24_188, 106, 10, 1, 1, 4, 4, 0, 34],
    [17, 25, 23_337_092, 447, 11, 24_868, 374, 10, 1, 1, 2, 4, 0, 30],
];
#[rustfmt::skip]
const STOCK: [[u64; 14]; 4] = [
    [3, 5, 96_523_268, 715, 10, 22_596, 13, 20, 0, 0, 0, 0, 0, 0],
    [4, 7, 74_581_976, 798, 10, 23_691, 40, 20, 0, 0, 0, 0, 0, 0],
    [5, 9, 62_471_038, 863, 11, 23_976, 129, 20, 0, 0, 0, 0, 0, 0],
    [7, 10, 59_559_441, 989, 11, 24_690, 805, 20, 0, 0, 0, 0, 0, 0],
];

fn row(kind: Pieces, r: &[u64; 14], table: Vec<u64>) -> Row {
    Row {
        kind,
        t: r[0] as u16,
        n: r[1] as u16,
        weights: [r[8] as i32, r[9] as i32, r[10] as i32, r[11] as i32, r[12] as i32],
        dense: r[13] as i32,
        variance: r[2],
        bound: r[3],
        bits: r[4] as u32,
        hidden: r[5],
        attempts: r[6] as usize,
        cells: r[7],
        table,
    }
}

/// The place of the size in a list of rows, or the length of the list.
fn place(rows: &[[u64; 14]], t: u16, n: u16) -> usize {
    let mut at = rows.len();
    for a in 0..rows.len() {
        if rows[a][0] == u64::from(t) && rows[a][1] == u64::from(n) {
            at = a;
        }
    }
    at
}

impl Row {
    /// The row of a kind of pieces that bears T - 1 corrupt parties among N, if there is one.
    pub fn find(kind: Pieces, t: u16, n: u16) -> Option<Row> {
        match kind {
            Pieces::Narrow => {
                let at = place(&NARROW, t, n);
                if at < NARROW.len() { Some(row(kind, &NARROW[at], tables::narrow(at))) } else { None }
            }
            Pieces::Stock => {
                let at = place(&STOCK, t, n);
                if at < STOCK.len() { Some(row(kind, &STOCK[at], tables::stock(at))) } else { None }
            }
        }
    }
    /// The three bytes that name the row in a group record.
    pub(crate) fn name(&self) -> [u8; 3] {
        [if self.kind == Pieces::Narrow { 1 } else { 2 }, self.t as u8, self.n as u8]
    }
    /// The row that three bytes name.
    pub(crate) fn named(b: &[u8]) -> Option<Row> {
        match b[0] {
            1 => Row::find(Pieces::Narrow, b[1].into(), b[2].into()),
            2 => Row::find(Pieces::Stock, b[1].into(), b[2].into()),
            _ => None,
        }
    }
    /// N, the number of parties.
    pub fn parties(&self) -> usize {
        self.n.into()
    }
    /// The attempts of a session.
    pub fn attempts(&self) -> usize {
        self.attempts
    }
    /// V, 10,000 B, the cells in a unit, the bits of a commitment's coefficient, and the deviation that steering reads.
    pub fn numbers(&self) -> [u64; 5] {
        [self.variance, self.bound, self.cells, self.bits.into(), self.hidden]
    }
    /// The accept table.
    pub fn table(&self) -> &[u64] {
        &self.table
    }
    /// The largest size of a coefficient in each part of a piece.
    pub(crate) fn range(&self) -> (i32, i32) {
        let w = &self.weights;
        if self.kind == Pieces::Narrow { ((w[0] + w[1] + w[2] + w[3] + w[4]) / 2, 1) } else { (4, 4) }
    }
    /// Bytes of one padded commitment.
    pub(crate) fn padded_len(&self) -> usize {
        32 * self.bits as usize * K
    }
    /// Bytes of what a parcel hides: the piece, the lasting key and a key for each other party.
    pub(crate) fn share_len(&self) -> usize {
        PIECE + 32 * self.parties()
    }
}
