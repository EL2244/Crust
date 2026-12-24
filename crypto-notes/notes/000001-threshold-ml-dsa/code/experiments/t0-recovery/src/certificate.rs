//! The proof, in integers, that a set of tight rows leaves one point.
//!
//! Orient each tight row g so that a feasible step d has <g, d> >= 0. Let weights W_i >= 0 give e = sum W_i g_i, and
//! let the rows of weight at least HEAVY have a Gram matrix G >= I/16. Then
//! HEAVY |d|/4 <= HEAVY sum over heavy rows of <g, d> <= <e, d> <= |e| |d|, so d = 0 if 16 |e|^2 < HEAVY^2.
use crate::row::{Row, cholesky, newton};
use crate::{N, TAU};

/// The largest weight that find gives.
const TOP: f64 = (1u64 << 40) as f64;
/// The least weight of a heavy row.
const HEAVY: i64 = 1 << 20;
/// The scale of the factor.
const SCALE: i128 = 1 << 20;

/// Weights for the rows, and a factor F with 2^40 G - F F^T diagonally dominant by 2^40/16.
pub struct Certificate {
    /// One weight for each row.
    pub weights: Vec<i64>,
    /// The factor.
    pub factor: Vec<[i64; N]>,
}

/// The Gram matrix of the heavy rows.
fn gram(rows: &[Row], weights: &[i64]) -> Vec<[i64; N]> {
    let mut g = vec![[0; N]; N];
    for (row, &w) in rows.iter().zip(weights) {
        if w >= HEAVY {
            for k in 0..TAU {
                for n in 0..TAU {
                    g[row.at[k] as usize][row.at[n] as usize] += row.sign[k] as i64 * row.sign[n] as i64;
                }
            }
        }
    }
    g
}

impl Certificate {
    /// Looks for a certificate. The sum of exp(-<g, d>) has a least point exactly when the rows span R^256
    /// positively, and its terms at that point are weights with e = 0.
    pub fn find(rows: &[Row]) -> Option<Self> {
        let cone: Vec<Row> = rows.iter().map(|row| Row { u: 0, ..*row }).collect();
        let mut d = [0.0; N];
        if rows.len() <= N || !newton(&cone, 0.0, 1.0, true, 1e-11, &mut d) {
            return None;
        }
        let top = cone.iter().fold(f64::MIN, |m, row| m.max(-row.dot(&d)));
        let weights: Vec<i64> =
            cone.iter().map(|row| (TOP * (-row.dot(&d) - top).exp()).round() as i64).collect();
        let mut g: Vec<[f64; N]> = gram(rows, &weights).iter().map(|line| line.map(|v| v as f64)).collect();
        for i in 0..N {
            g[i][i] -= 0.125;
        }
        if !cholesky(&mut g) {
            return None;
        }
        let mut factor = vec![[0; N]; N];
        for i in 0..N {
            for j in 0..=i {
                factor[i][j] = (g[i][j] * SCALE as f64).round() as i64;
            }
        }
        let found = Self { weights, factor };
        if found.check(rows) { Some(found) } else { None }
    }

    /// The least m such that the first m rows have a certificate, by bisection. None if all rows together have none.
    pub fn least(rows: &[Row]) -> Option<usize> {
        Self::find(rows)?;
        let (mut low, mut high) = (N, rows.len());
        while high > low + 1 {
            let m = (low + high) / 2;
            *(if Self::find(&rows[..m]).is_some() { &mut high } else { &mut low }) = m;
        }
        Some(high)
    }

    /// Checks the certificate. If it passes, no d other than 0 has <g, d> >= 0 for all rows g.
    pub fn check(&self, rows: &[Row]) -> bool {
        if self.weights.len() != rows.len() || self.factor.len() != N {
            return false;
        }
        // These limits, and the first one on e below, keep all sums far inside their types.
        if rows.len() > 1 << 20 || self.factor.iter().flatten().any(|v| v.unsigned_abs() > 1 << 41) {
            return false;
        }
        let (mut e, heavy) = ([0i128; N], HEAVY as i128);
        for (row, &w) in rows.iter().zip(&self.weights) {
            if w < 0 {
                return false;
            }
            for k in 0..TAU {
                e[row.at[k] as usize] += w as i128 * row.sign[k] as i128;
            }
        }
        if e.iter().any(|v| v.abs() >= heavy) || 16 * e.iter().map(|v| v * v).sum::<i128>() >= heavy * heavy {
            return false;
        }
        let g = gram(rows, &self.weights);
        for i in 0..N {
            let mut room = -SCALE * SCALE / 16;
            for j in 0..N {
                let mut entry = SCALE * SCALE * g[i][j] as i128;
                for k in 0..N {
                    entry -= self.factor[i][k] as i128 * self.factor[j][k] as i128;
                }
                room += if i == j { entry } else { -entry.abs() };
            }
            if room < 0 {
                return false;
            }
        }
        true
    }
}
