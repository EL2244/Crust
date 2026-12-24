//! The choice of a shift that keeps a commitment far from the edges of its rounding cells. All data are public, and
//! any choice is safe.
use crate::table::Entry;
use mldsa::ring::{add_assign, intt};
use mldsa::round::high_bits;
use mldsa::{Matrix, Q, Set};
use nilas::vector::{K, VecK, rotate};

/// The distance from the middle of a cell, in units of 2^-16 cells, beyond which a value counts against a shift. The
/// margin of 5,900 units is 2.6 deviations of the noise, where the square of the excess follows the normal tail.
const SAFE: u16 = 32768 - 5900;

/// The first two columns of the matrix, and the places in their cells of all rotations of the first.
pub struct Steer {
    columns: [VecK; 2],
    turned: Vec<[u16; 768]>,
}

/// The place of x in its cell. Places add up mod 2^16, to within one unit.
fn phase(x: u32) -> u16 {
    (((x as u64) << 20) / (Q as u64 - 1)) as u16
}

/// Entry m is the coefficient m - 512 of p, continued with a change of sign after each 256.
fn unrolled(p: &[u32; 256]) -> [u16; 768] {
    let mut out = [0; 768];
    for j in 0..256 {
        out[j] = phase(p[j]);
        out[256 + j] = 0u16.wrapping_sub(phase(p[j]));
        out[512 + j] = phase(p[j]);
    }
    out
}

fn row_score(w: &[u16; 256], turned: &[u16]) -> u32 {
    let mut score: u32 = 0;
    for j in 0..256 {
        let over = ((w[j].wrapping_add(turned[j]) as i16).unsigned_abs().saturating_sub(SAFE) >> 3) as u32;
        score = score.wrapping_add(over.wrapping_mul(over));
    }
    score
}

fn phases(w: &VecK) -> [[u16; 256]; K] {
    let mut out = [[0; 256]; K];
    for i in 0..K {
        for j in 0..256 {
            out[i][j] = phase(w[i][j]);
        }
    }
    out
}

fn shifted(w: &VecK, column: &VecK, g: u16) -> VecK {
    let mut out = *w;
    for i in 0..K {
        add_assign(&mut out[i], &rotate(&column[i], g));
    }
    out
}

impl Steer {
    /// Prepares the columns.
    pub fn new(a: &Matrix) -> Steer {
        let mut columns = [[[0; 256]; K]; 2];
        let mut turned = Vec::new();
        for i in 0..K {
            columns[0][i] = a.rows[i][0];
            columns[1][i] = a.rows[i][1];
            intt(&mut columns[0][i]);
            intt(&mut columns[1][i]);
            turned.push(unrolled(&columns[0][i]));
        }
        Steer { columns, turned }
    }

    fn score(&self, w: &[[u16; 256]; K], a: usize) -> u32 {
        let mut total: u32 = 0;
        for i in 0..K {
            total = total.wrapping_add(row_score(&w[i], &self.turned[i][512 - a..768 - a]));
        }
        total
    }

    /// The least score among the 512 rotations of the first column, and its exponent.
    fn best(&self, w: &VecK) -> (u32, u16) {
        let at = phases(w);
        let mut least = u32::MAX;
        let mut found = 0;
        for a in 0..512 {
            let score = self.score(&at, a);
            if score < least {
                least = score;
                found = a as u16;
            }
        }
        (least, found)
    }

    /// The entry for the commitment w of this nonce, under the best of 512 times count shifts, for count up to 16.
    pub fn entry(&self, nonce: u32, w: &VecK, count: u16) -> Entry {
        let mut least = u32::MAX;
        let mut shift = 0;
        for b in 0..count {
            let (score, a) = self.best(&shifted(w, &self.columns[1], b));
            if score < least {
                least = score;
                shift = 512 * b + a;
            }
        }
        let moved = shifted(&shifted(w, &self.columns[0], shift % 512), &self.columns[1], shift / 512);
        let mut w1 = [[0; 256]; K];
        for i in 0..K {
            w1[i] = high_bits(Set::MlDsa65, &moved[i]);
        }
        Entry { nonce, shift, w1 }
    }
}
