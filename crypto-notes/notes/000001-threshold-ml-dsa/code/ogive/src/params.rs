//! The forms and the rows of parameters, in the names of the specification.

/// The polynomials of the first and of the second part of a vector.
pub(crate) const L1: usize = 5;
pub(crate) const K2: usize = 6;
/// The values in half of an image and in half of a response.
pub(crate) const HALF_W: usize = 128 * K2;
pub(crate) const HALF_Z: usize = 128 * L1;
/// The prime p' of responses, and the bytes of half a response at 20 bits a value.
pub(crate) const P: u32 = 1_048_573;
pub(crate) const PART: usize = HALF_Z * 20 / 8;
/// 2 gamma_2, the width of an interval of HighBits.
pub(crate) const CELL: u32 = 523_776;
/// The most attempts of a block, places of a list, attempts or kits of a pool, and slots of a reply.
pub(crate) const BLOCK: usize = 64;
pub(crate) const PLACES: usize = 64;
pub(crate) const POOL: usize = 4096;
pub(crate) const SLOTS: usize = 8;
/// Bytes of the seed of a pad, of a gate and of the fresh strings of a pool.
pub(crate) const SEED: usize = 48;

/// The form of signing, which a key serves for life.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Form {
    /// Three signers under one test, in three rounds.
    Three,
    /// Two pairs with local tests, in three rounds.
    Pairs,
    /// Two pairs with local tests, in two rounds.
    Slots,
}

/// The distribution of the pieces of the key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pieces {
    /// As FIPS 204 draws a secret key.
    Stock,
    /// Rebalanced Gaussian pieces.
    Gaussian,
}

/// A row of parameters, which a description names by its number.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Row {
    pub(crate) number: u8,
    /// N on the rows of three signers, and 0 on the rows of two pairs.
    pub(crate) n: u16,
    pub(crate) pieces: Pieces,
    /// 256 times the variances of a Gaussian piece.
    pub(crate) piece: [u64; 2],
    /// The variance V of a nonce's second part; the first has 32 V.
    pub(crate) v: u64,
    pub(crate) hid: u64,
    /// L of the grid for images, or 0 for cells.
    pub(crate) grid: u32,
    /// Three signers: g, the bits of the circle, a, 10^4 B and 10^3 times the level.
    pub(crate) g: u32,
    pub(crate) bits: u32,
    pub(crate) a: u32,
    pub(crate) bnd: u64,
    pub(crate) level: u64,
    /// Two pairs: the integers of Rime's row for 2 of 2.
    pub(crate) ln_mz: u64,
    pub(crate) nom: u64,
    pub(crate) tilt: i64,
    pub(crate) off: i64,
    pub(crate) nb: u32,
}

/// Three signers: number, N, 256 times the variances of a piece (0 for stock), V, hid, L, g, bits, a, bnd, level.
#[rustfmt::skip]
const THREE: [[u64; 12]; 12] = [
    [1, 3, 0, 0, 129_600_000, 20_000, 0, 3, 6, 2, 781, 1303],
    [2, 4, 0, 0, 129_600_000, 20_000, 0, 3, 6, 2, 832, 1381],
    [3, 5, 0, 0, 129_600_000, 20_000, 0, 3, 6, 2, 877, 1450],
    [4, 3, 13_994, 571, 123_000_000, 19_500, 0, 4, 7, 2, 566, 919],
    [5, 4, 13_994, 571, 129_600_000, 20_000, 0, 3, 6, 2, 585, 1005],
    [6, 5, 13_994, 571, 129_600_000, 20_000, 0, 3, 6, 2, 616, 1052],
    [7, 3, 0, 0, 133_300_000, 20_000, 32, 3, 6, 2, 769, 1284],
    [8, 4, 0, 0, 133_300_000, 20_000, 32, 3, 6, 2, 820, 1362],
    [9, 5, 0, 0, 133_300_000, 20_000, 32, 3, 6, 2, 864, 1430],
    [10, 3, 13_994, 571, 126_800_000, 19_500, 32, 4, 7, 2, 558, 907],
    [11, 4, 13_994, 571, 126_800_000, 19_500, 32, 3, 6, 2, 592, 1015],
    [12, 5, 13_994, 571, 126_800_000, 19_500, 32, 3, 6, 2, 623, 1062],
];
/// Two pairs: number, 256 times the variances of a piece, V, hid, L, lnMZ, nom, tilt, -off, nb.
#[rustfmt::skip]
const PAIRS: [[u64; 11]; 4] = [
    [13, 0, 0, 222_800_000, 21_372, 0, 6_652_000_000, 18_950_000, 32, 32_711_544_669, 5],
    [14, 14_689, 557, 210_000_000, 20_765, 0, 4_565_000_000, 8_840_000, 36, 40_888_982_674, 6],
    [15, 0, 0, 222_800_000, 21_109, 22, 6_652_000_000, 18_950_000, 32, 32_711_544_669, 5],
    [16, 14_689, 557, 210_000_000, 20_494, 24, 4_565_000_000, 8_840_000, 36, 40_888_982_674, 6],
];

fn kind(variance: u64) -> Pieces {
    if variance == 0 { Pieces::Stock } else { Pieces::Gaussian }
}
fn three(x: &[u64; 12]) -> Row {
    Row {
        number: x[0] as u8,
        n: x[1] as u16,
        pieces: kind(x[2]),
        piece: [x[2], x[3]],
        v: x[4],
        hid: x[5],
        grid: x[6] as u32,
        g: x[7] as u32,
        bits: x[8] as u32,
        a: x[9] as u32,
        bnd: x[10],
        level: x[11],
        ln_mz: 0,
        nom: 0,
        tilt: 0,
        off: 0,
        nb: 0,
    }
}
fn pairs(x: &[u64; 11]) -> Row {
    Row {
        number: x[0] as u8,
        n: 0,
        pieces: kind(x[1]),
        piece: [x[1], x[2]],
        v: x[3],
        hid: x[4],
        grid: x[5] as u32,
        g: 0,
        bits: 0,
        a: 0,
        bnd: 0,
        level: 0,
        ln_mz: x[6],
        nom: x[7],
        tilt: x[8] as i64,
        off: -(x[9] as i64),
        nb: x[10] as u32,
    }
}

impl Row {
    /// The row of a number from 1 to 16.
    pub fn find(number: u8) -> Option<Row> {
        let at = usize::from(number);
        if at >= 1 && at <= THREE.len() {
            Some(three(&THREE[at - 1]))
        } else if at > THREE.len() && at <= THREE.len() + PAIRS.len() {
            Some(pairs(&PAIRS[at - 1 - THREE.len()]))
        } else {
            None
        }
    }
    /// The number that a description carries.
    pub fn number(&self) -> u8 {
        self.number
    }
    /// The distribution of the pieces.
    pub fn pieces(&self) -> Pieces {
        self.pieces
    }
    /// Whether images lie on a grid.
    pub fn on_grid(&self) -> bool {
        self.grid != 0
    }
    /// Whether the row serves three signers.
    pub(crate) fn three(&self) -> bool {
        self.n != 0
    }
    /// The modulus of committed values: 1,024 cells, or 16 L points.
    pub(crate) fn modulus(&self) -> u32 {
        if self.grid == 0 { 1024 } else { 16 * self.grid }
    }
    /// The size of the circle, and lo.
    pub(crate) fn circle(&self) -> usize {
        1 << self.bits
    }
    pub(crate) fn lo(&self) -> u32 {
        self.a << self.g
    }
}

#[cfg(test)]
mod tests {
    use super::Row;

    #[test]
    fn rows_are_those_of_the_specification() {
        let listed = harness::vectors::read(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/rows.txt"));
        assert_eq!(listed.len(), 16);
        for (at, (name, value)) in listed.iter().enumerate() {
            let r = Row::find(at as u8 + 1).unwrap();
            let kind =
                if r.piece[0] == 0 { "stock".into() } else { format!("{}, {}", r.piece[0], r.piece[1]) };
            let both = format!("{kind} | {} | {} | {}", r.v as f64 / 1e5, r.hid, r.grid);
            let own = if r.three() {
                format!("{} | {both} | {} | {} | {} | {} | {}", r.n, r.g, r.bits, r.a, r.bnd, r.level)
            } else {
                let (ln, nom) = (r.ln_mz as f64 / 1e6, r.nom as f64 / 1e3);
                format!("{both} | {ln} | {nom} | {} | {} | {}", r.tilt, -r.off, r.nb)
            };
            assert_eq!((name, value), (&format!("row {}", r.number), &own));
        }
        assert!(Row::find(0).is_none() && Row::find(17).is_none());
    }
}
