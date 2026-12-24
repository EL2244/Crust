//! Packed Shamir sharing over F_q. Helper j (from 0) holds the value at x = j + 1 of a polynomial whose values at
//! the k *lanes* 0, -1, ..., -(k - 1) are the secrets, one attempt each. This file holds the public weights:
//! from all points to the lanes, from the lanes to a point, the test that points fit a degree, and the tables
//! by which a dealer fills a sharing from the points that seeds give.
use crate::field::{Q, add, inverse, mul, neg, sub};
use alloc::vec::Vec;

/// The place of helper j.
pub fn point(j: usize) -> u32 {
    (j + 1) as u32
}

/// The place of lane s.
pub fn lane(s: usize) -> u32 {
    (Q - s as u32) % Q
}

/// For each target x, the weights w_i with f(x) = sum_i w_i f(nodes_i) for every f of degree below the number
/// of nodes. Nodes are distinct.
pub fn weights(nodes: &[u32], targets: &[u32]) -> Vec<Vec<u32>> {
    let n = nodes.len();
    let mut denominators = Vec::with_capacity(n);
    for i in 0..n {
        let mut den = 1;
        for j in 0..n {
            if j != i {
                den = mul(den, sub(nodes[i], nodes[j]));
            }
        }
        denominators.push(inverse(den));
    }
    let mut out = Vec::with_capacity(targets.len());
    for t in 0..targets.len() {
        let x = targets[t];
        let mut row = Vec::with_capacity(n);
        let mut at_node = n;
        for i in 0..n {
            if nodes[i] == x {
                at_node = i;
            }
        }
        for i in 0..n {
            if at_node < n {
                row.push(if i == at_node { 1 } else { 0 });
            } else {
                let mut num = denominators[i];
                for j in 0..n {
                    if j != i {
                        num = mul(num, sub(x, nodes[j]));
                    }
                }
                row.push(num);
            }
        }
        out.push(row);
    }
    out
}

/// The inverse of a square matrix, or None if it is singular (Gauss and Jordan, on public values).
pub fn invert(matrix: &[Vec<u32>]) -> Option<Vec<Vec<u32>>> {
    let n = matrix.len();
    let mut a: Vec<Vec<u32>> = Vec::with_capacity(n);
    for i in 0..n {
        let mut row = matrix[i].clone();
        for j in 0..n {
            row.push(if i == j { 1 } else { 0 });
        }
        a.push(row);
    }
    let mut singular = false;
    for c in 0..n {
        let mut pivot = n;
        for r in c..n {
            if pivot == n && a[r][c] != 0 {
                pivot = r;
            }
        }
        if pivot == n {
            singular = true;
            pivot = c;
        }
        a.swap(c, pivot);
        // A zero pivot makes the result worthless, and the caller learns it from singular.
        let scale = inverse(a[c][c]);
        for j in 0..2 * n {
            a[c][j] = mul(a[c][j], scale);
        }
        for r in 0..n {
            if r != c && a[r][c] != 0 {
                let f = a[r][c];
                for j in 0..2 * n {
                    a[r][j] = sub(a[r][j], mul(f, a[c][j]));
                }
            }
        }
    }
    if singular {
        return None;
    }
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(a[i][n..].to_vec());
    }
    Some(out)
}

/// sum_i row_i values_i.
pub fn dot(row: &[u32], values: &[u32]) -> u32 {
    let mut sum: u64 = 0;
    for i in 0..row.len() {
        // Sums of up to 32 products stay below 2^52.
        sum += row[i] as u64 * values[i] as u64;
        if i % 32 == 31 {
            sum = crate::field::reduce(sum) as u64;
        }
    }
    crate::field::reduce(sum)
}

/// The shape of a batch: m helpers, at most h corrupt, k lanes, degree d = h + k - 1 with 2 d < m, and the public
/// tables that follow.
pub struct Geometry {
    /// Helpers.
    pub m: usize,
    /// Corrupt helpers borne.
    pub h: usize,
    /// Lanes.
    pub k: usize,
    /// Degree of a sharing.
    pub d: usize,
    /// k rows of m weights: the lanes of the polynomial of degree m - 1 through all points.
    pub to_lanes: Vec<Vec<u32>>,
    /// m rows of k weights: the points of the polynomial of degree k - 1 through the lanes.
    pub to_points: Vec<Vec<u32>>,
    /// For each dealer, the d + 1 helpers that fill its random sharings from seeds.
    pub seeded: Vec<Vec<usize>>,
    /// For each dealer and each helper, the weights over the seeded points, or empty for a seeded helper.
    pub fill: Vec<Vec<Vec<u32>>>,
    /// For each dealer, the k helpers whose points of a cover follow from the others: itself first.
    pub solved: Vec<Vec<usize>>,
    /// For each dealer, k rows of weights over all m points (zero on solved helpers) that give the solved points.
    pub cover: Vec<Vec<Vec<u32>>>,
    /// m - h rows of m weights that make m - h uniform sharings of m dealt ones (a Vandermonde matrix).
    pub extract: Vec<Vec<u32>>,
}

/// The tables of all dealers, built one dealer at a time.
struct Tables {
    seeded: Vec<Vec<usize>>,
    fill: Vec<Vec<Vec<u32>>>,
    solved: Vec<Vec<usize>>,
    cover: Vec<Vec<Vec<u32>>>,
}

/// Whether j is in the list.
fn listed(list: &[usize], j: usize) -> bool {
    let mut found = false;
    for i in 0..list.len() {
        if list[i] == j {
            found = true;
        }
    }
    found
}

/// Adds dealer i's tables: the d + 1 helpers after i fill its random sharings from seeds, and i with the k - 1
/// helpers after it solve its covers. False if a system is singular, which no valid shape allows.
fn dealer_tables(
    t: &mut Tables,
    i: usize,
    m: usize,
    d: usize,
    k: usize,
    points: &[u32],
    to_lanes: &[Vec<u32>],
) -> bool {
    let mut seeds = Vec::with_capacity(d + 1);
    let mut nodes = Vec::with_capacity(d + 1);
    for step in 1..d + 2 {
        seeds.push((i + step) % m);
        nodes.push(point((i + step) % m));
    }
    let all = weights(&nodes, points);
    let mut rows = Vec::with_capacity(m);
    for j in 0..m {
        rows.push(if listed(&seeds, j) { Vec::new() } else { all[j].clone() });
    }
    t.seeded.push(seeds);
    t.fill.push(rows);
    let mut unknown = Vec::with_capacity(k);
    for step in 0..k {
        unknown.push((i + step) % m);
    }
    let mut square = Vec::with_capacity(k);
    for s in 0..k {
        let mut row = Vec::with_capacity(k);
        for u in 0..k {
            row.push(to_lanes[s][unknown[u]]);
        }
        square.push(row);
    }
    let inv = match invert(&square) {
        Some(inv) => inv,
        None => return false,
    };
    let mut rows = Vec::with_capacity(k);
    for u in 0..k {
        let mut row = alloc::vec![0u32; m];
        for j in 0..m {
            if !listed(&unknown, j) {
                let mut sum = 0;
                for s in 0..k {
                    sum = add(sum, mul(inv[u][s], to_lanes[s][j]));
                }
                row[j] = neg(sum);
            }
        }
        rows.push(row);
    }
    t.solved.push(unknown);
    t.cover.push(rows);
    true
}

impl Geometry {
    /// The tables for m helpers, h corrupt and k lanes, or None unless 1 <= k <= h + 1, 2 <= m and
    /// 2 (h + k - 1) < m <= 128.
    pub fn new(m: usize, h: usize, k: usize) -> Option<Geometry> {
        // Two helpers at least, so that no dealer seeds itself.
        // At most 128 helpers, the range for which the check's error is printed.
        if m < 2 || m > crate::key::MOST_HELPERS || h > m || k == 0 || k > h + 1 || 2 * (h + k - 1) >= m {
            return None;
        }
        let d = h + k - 1;
        let mut points = Vec::with_capacity(m);
        for j in 0..m {
            points.push(point(j));
        }
        let mut lanes = Vec::with_capacity(k);
        for s in 0..k {
            lanes.push(lane(s));
        }
        let to_lanes = weights(&points, &lanes);
        let to_points = weights(&lanes, &points);
        let mut tables =
            Tables { seeded: Vec::new(), fill: Vec::new(), solved: Vec::new(), cover: Vec::new() };
        let mut ok = true;
        for i in 0..m {
            if !dealer_tables(&mut tables, i, m, d, k, &points, &to_lanes) {
                ok = false;
            }
        }
        if !ok {
            return None;
        }
        let mut extract = Vec::with_capacity(m - h);
        for o in 0..m - h {
            let mut row = Vec::with_capacity(m);
            for i in 0..m {
                row.push(crate::field::pow(point(i), o as u32));
            }
            extract.push(row);
        }
        let Tables { seeded, fill, solved, cover } = tables;
        Some(Geometry { m, h, k, d, to_lanes, to_points, seeded, fill, solved, cover, extract })
    }

    /// The lanes of the polynomial through all m points.
    pub fn lanes(&self, points: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.k);
        for s in 0..self.k {
            out.push(dot(&self.to_lanes[s], points));
        }
        out
    }

    /// Helper j's point of the polynomial of degree k - 1 through the lanes.
    pub fn at(&self, j: usize, lanes: &[u32]) -> u32 {
        dot(&self.to_points[j], lanes)
    }

    /// Whether the m points lie on one polynomial of degree at most degree.
    pub fn fits(&self, points: &[u32], degree: usize) -> bool {
        if degree + 1 >= self.m {
            return true;
        }
        let mut nodes = Vec::with_capacity(degree + 1);
        for j in 0..degree + 1 {
            nodes.push(point(j));
        }
        let mut rest = Vec::with_capacity(self.m - degree - 1);
        for j in degree + 1..self.m {
            rest.push(point(j));
        }
        let rows = weights(&nodes, &rest);
        let mut ok = true;
        for r in 0..rows.len() {
            if dot(&rows[r], &points[..degree + 1]) != points[degree + 1 + r] {
                ok = false;
            }
        }
        ok
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn eval(coefficients: &[u32], x: u32) -> u32 {
        let mut v = 0;
        for c in coefficients.iter().rev() {
            v = add(mul(v, x), *c);
        }
        v
    }

    #[test]
    fn lanes_points_and_fit() {
        let g = Geometry::new(9, 2, 3).unwrap();
        assert_eq!(g.d, 4);
        let f = [5u32, 7, 11, 13, 17];
        let points: Vec<u32> = (0..9).map(|j| eval(&f, point(j))).collect();
        let lanes = g.lanes(&points);
        for s in 0..3 {
            assert_eq!(lanes[s], eval(&f, lane(s)));
        }
        assert!(g.fits(&points, 4) && !g.fits(&points, 3));
        let mut bad = points.clone();
        bad[8] = add(bad[8], 1);
        assert!(!g.fits(&bad, 4) && g.fits(&bad, 8));
        let p: Vec<u32> = (0..9).map(|j| g.at(j, &[1, 2, 3])).collect();
        assert_eq!(g.lanes(&p), alloc::vec![1, 2, 3]);
        assert!(Geometry::new(8, 2, 3).is_none() && Geometry::new(9, 2, 4).is_none());
    }

    #[test]
    fn covers_have_zero_lanes() {
        let g = Geometry::new(11, 3, 3).unwrap();
        for i in 0..11 {
            let mut points: Vec<u32> = (0..11).map(|j| (j as u32 * 7919 + 3) % Q).collect();
            for u in 0..3 {
                points[g.solved[i][u]] = 0;
            }
            let mut solved = [0u32; 3];
            for u in 0..3 {
                solved[u] = dot(&g.cover[i][u], &points);
            }
            for u in 0..3 {
                points[g.solved[i][u]] = solved[u];
            }
            assert_eq!(g.lanes(&points), alloc::vec![0, 0, 0]);
        }
    }
}
