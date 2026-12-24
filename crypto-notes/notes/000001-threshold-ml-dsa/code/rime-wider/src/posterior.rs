//! With group estimates, each piece that a party holds is replaced, in its rest, by the piece less its mean given the
//! party's own estimates. The weights of that mean are public: they follow from which pieces each group holds and from
//! the ratio of the noise's variance to the piece's, so they are computed once at load, in floating point, and rounded
//! to integers. What a rest subtracts is then an integer combination of the estimates alone.
use crate::Parties;
use crate::params::Row;

/// The weights of the row for the pieces that a party holds and its groups, in units of 2^-fixed.
pub(crate) fn of(row: &Row, held: &[Parties], groups: &[Parties], fixed: u32) -> Vec<i64> {
    weights(held, groups, &ratios(row, groups), fixed)
}

/// For each group, the ratio of its noise's variance to a piece's in the first part, which serves both parts. At the
/// four rows the ratio of the second part differs from it by under 0.04%.
pub(crate) fn ratios(row: &Row, groups: &[Parties]) -> Vec<f64> {
    let piece = row.piece[0].0 as f64 / row.piece[0].1 as f64;
    let mut out = Vec::with_capacity(groups.len());
    for g in 0..groups.len() {
        let noise = match row.estimates.noise_of(groups[g].count_ones() as u16) {
            Some(v) => v[0].0 as f64 / v[0].1 as f64,
            None => row.noise[0].0 as f64 / row.noise[0].1 as f64,
        };
        out.push(noise / piece);
    }
    out
}

/// The weights of the mean of each piece given the estimates: with r_G the ratio of group G's noise to a piece's and
/// F the 0/1 matrix of the groups against the pieces (a one where all of G hold the piece), the mean is
/// (I + sum_G f_G f_G^T / r_G)^-1 sum_G f_G h_G / r_G. The weights are in units of 2^-fixed and rounded, one row of
/// groups.len() weights for each piece, piece after piece.
pub(crate) fn weights(held: &[Parties], groups: &[Parties], ratios: &[f64], fixed: u32) -> Vec<i64> {
    let (np, ng) = (held.len(), groups.len());
    // The pieces that each group holds.
    let mut lists = Vec::with_capacity(ng);
    for g in 0..ng {
        let mut list = Vec::new();
        for m in 0..np {
            if held[m] & groups[g] == groups[g] {
                list.push(m);
            }
        }
        lists.push(list);
    }
    // a = I + sum_G f_G f_G^T / r_G, lower triangle, then its Cholesky factor in place.
    let mut a = vec![0f64; np * np];
    for m in 0..np {
        a[m * np + m] = 1.0;
    }
    for g in 0..ng {
        let (list, w) = (&lists[g], 1.0 / ratios[g]);
        for x in 0..list.len() {
            for y in 0..x + 1 {
                a[list[x] * np + list[y]] += w;
            }
        }
    }
    for j in 0..np {
        let mut d = a[j * np + j];
        for k in 0..j {
            d -= a[j * np + k] * a[j * np + k];
        }
        let d = d.sqrt();
        a[j * np + j] = d;
        for i in j + 1..np {
            let mut s = a[i * np + j];
            for k in 0..j {
                s -= a[i * np + k] * a[j * np + k];
            }
            a[i * np + j] = s / d;
        }
    }
    // Column g of M solves a x = f_G / r_G: forward, then backward.
    let scale = (1u64 << fixed) as f64;
    let mut out = vec![0i64; np * ng];
    let mut x = vec![0f64; np];
    for g in 0..ng {
        x.fill(0.0);
        for m in 0..lists[g].len() {
            x[lists[g][m]] = 1.0 / ratios[g];
        }
        for i in 0..np {
            let mut s = x[i];
            for k in 0..i {
                s -= a[i * np + k] * x[k];
            }
            x[i] = s / a[i * np + i];
        }
        for step in 0..np {
            let i = np - 1 - step;
            let mut s = x[i];
            for k in i + 1..np {
                s -= a[k * np + i] * x[k];
            }
            x[i] = s / a[i * np + i];
        }
        for m in 0..np {
            out[m * ng + g] = (x[m] * scale).round() as i64;
        }
    }
    out
}
