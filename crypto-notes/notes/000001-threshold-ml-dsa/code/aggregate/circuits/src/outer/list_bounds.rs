//! The analysis of one level of the outer format, whose folds are affine and follow samples of both halves
//! (aggregate-proof-system.md sections 7.3 and 9): the list at an agreement, the error of a draw of points
//! and the size of the list decoder. Any agreement that meets the conditions gives sound lines.
use super::params::OUTER_SAMPLES;

/// The most gates, in bits, that the extractor may take to decode level 0.
pub const MOST_EXTRACTION: f64 = 102.0;
/// The bits of the field of the draws.
pub const Q_BITS: f64 = 64.0 * super::params::OUTER_ED as f64;

/// A level's code: 2^depth rows, and tables of 2^n coefficients folded from 2^k columns.
#[derive(Clone, Copy, Debug)]
pub struct Shape {
    /// The variables of a folded table.
    pub n: usize,
    /// The folds of the level.
    pub k: usize,
    /// The log of the rows.
    pub depth: usize,
}
/// What an agreement gives.
#[derive(Clone, Debug, PartialEq)]
pub struct Analysis {
    /// The agreement A.
    pub agree: u64,
    /// The list L at agreement A - 1.
    pub list: u64,
    /// The share of rows on which a polynomial outside the list agrees with the folded word.
    pub alpha: f64,
    /// The log of the chance that the points of each fold round are bad, in the order of the rounds.
    pub bad_points: Vec<f64>,
}

/// The most sets of agree rows or more of which any two share d rows at most; None at or below the Johnson
/// bound.
fn johnson(rows: u64, d: u64, agree: u64) -> Option<u64> {
    let (n, d, a) = (rows as u128, d as u128, agree as u128);
    let gap = (a * a).checked_sub(n * d).filter(|&g| g > 0)?;
    Some((n * a.checked_sub(d)? / gap) as u64)
}
/// The log of the chance that a draw of points is bad, for a list of L tuples and sampled sums of this total
/// degree. With rho = degree / Q and five points, the first term of section 9's epsilon is (Q^2 L)^3 rho^5 /
/// ((3Q/2)(3Q/2 - 1)(Q/2)), which a double holds as (8/9) Q^3 L^3 rho^5. The second term lies below 2^-125 of
/// the first, and so below a double's last bit.
fn bad_points(list: u64, degree: u64) -> f64 {
    let rho = (degree as f64).log2() - Q_BITS;
    3.0 * (Q_BITS + (list as f64).log2()) + (8.0f64 / 9.0).log2() + OUTER_SAMPLES as f64 * rho
}
/// The log of the gates of the list decoder for this many columns at degree d and this agreement, at 2^15
/// gates a product: an interpolation at the least multiplicity that serves, the search for roots, and the
/// test of each candidate.
pub fn decoder(rows: f64, d: f64, agree: f64, columns: usize) -> f64 {
    let r = (rows / d).sqrt();
    let mut m = 1.0f64;
    while m * agree < (d * (m + 0.5) * r).ceil() && m < 1e6 {
        m += 1.0
    }
    let s = (m + 0.5) * r;
    let (weighted, top) = ((d * s).ceil(), s.ceil() - 1.0);
    let j = top.min(((weighted - 1.0) / d).floor());
    let unknowns = weighted * (j + 1.0) - (d * j * (j + 1.0) / 2.0).floor();
    let equations = rows * m * (m + 1.0) / 2.0;
    let gap = agree * agree - rows * d;
    let list = if gap > 0.0 { (rows * (agree - d) / gap).floor() } else { f64::INFINITY };
    let roots = (d + 1.0) * top * (top + 1.0).powi(2) * (weighted + 4097.0);
    let products =
        4.0 * (top + 1.0) * unknowns * equations + roots + top * rows * (d + 1.0) + list * top * rows;
    (columns as f64 * products).log2() + 15.0
}

impl Shape {
    /// The rows: 2^depth.
    pub fn rows(&self) -> u64 {
        1 << self.depth
    }
    /// The degree bound D = 2^n - 1 + k, since each fold raises the degree by one.
    pub fn degree(&self) -> u64 {
        (1 << self.n) - 1 + self.k as u64
    }
    /// The analysis at agreement a, if (a - 1)^2 passes the rows times the degree and a is at most the rows
    /// less k.
    pub fn at(&self, a: u64) -> Option<Analysis> {
        let (rows, d, k) = (self.rows(), self.degree(), self.k as u64);
        let list = johnson(rows, d, a.checked_sub(1)?).filter(|_| a + k <= rows)?;
        Some(Analysis {
            agree: a,
            list,
            alpha: (a + k - 2) as f64 / rows as f64,
            // A round with 2^c pairs of columns samples sums of total degree d + 2^c at most.
            bad_points: (0..self.k).rev().map(|c| bad_points(list, d + (1 << c))).collect(),
        })
    }
    /// The log of the gates that decoding this level as level 0, with these columns, takes at agreement a.
    pub fn extraction(&self, a: u64, columns: usize) -> f64 {
        decoder(self.rows() as f64, self.degree() as f64, (a - 1) as f64, columns)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_johnson_bound_counts_the_list() {
        // n (a - d) / (a^2 - n d) at n = 64, d = 16, a = 40: 64 24 / 576.
        assert_eq!(johnson(64, 16, 40), Some(2));
        assert_eq!(johnson(64, 16, 32), None, "a^2 = n d is at the bound");
    }

    #[test]
    fn a_level_folds_its_degree_up() {
        let s = Shape { n: 10, k: 4, depth: 14 };
        assert_eq!(s.degree(), 1023 + 4);
        let a = s.at(8000).unwrap();
        assert_eq!(a.bad_points.len(), 4);
        assert!(
            a.bad_points.windows(2).all(|w| w[0] > w[1]),
            "the first round has the most pairs of columns"
        );
        assert!(s.at(1 << 14).is_none(), "no agreement past the rows less k");
    }
}
