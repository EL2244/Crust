//! Linear algebra over F_q and in the field of the locks.
use gyre_helped::extension::{Ext, F11};
use gyre_helped::field::{Q, add, inverse, mul};
use gyre_helped::key::{Public, V_E, poly_of};
use mldsa::ring::Matrix;

/// Solves a system in n unknowns by elimination. Each row holds n coefficients and then the right sides. It gives
/// the right sides for each unknown, or None if the rank is below n or a spare row does not fit.
pub fn solve(mut rows: Vec<Vec<u32>>, n: usize) -> Option<Vec<Vec<u32>>> {
    for c in 0..n {
        let p = (c..rows.len()).find(|&r| rows[r][c] != 0)?;
        rows.swap(c, p);
        let i = inverse(rows[c][c]);
        let pivot: Vec<u32> = rows[c][c..].iter().map(|&v| mul(v, i)).collect();
        for row in rows.iter_mut() {
            let f = u64::from(Q - row[c]);
            if f != u64::from(Q) {
                for (v, &p) in row[c..].iter_mut().zip(&pivot) {
                    *v = ((u64::from(*v) + f * u64::from(p)) % u64::from(Q)) as u32;
                }
            }
        }
        rows[c][c..].copy_from_slice(&pivot);
    }
    let fits = rows[n..].iter().all(|r| r[n..].iter().all(|&v| v == 0));
    fits.then(|| rows.into_iter().take(n).map(|r| r[n..].to_vec()).collect())
}

/// a over k in the field of the locks, or None if k is zero.
pub fn divide(a: F11, k: F11) -> Option<F11> {
    let mut rows = vec![vec![0; 12]; 11];
    for c in 0..11 {
        let mut unit = [0; 11];
        unit[c] = 1;
        let column = k.times(Ext(unit));
        (0..11).for_each(|r| rows[r][c] = column.0[r]);
    }
    (0..11).for_each(|r| rows[r][11] = a.0[r]);
    let x = solve(rows, 11)?;
    Some(Ext(std::array::from_fn(|r| x[r][0])))
}

/// Adds to 11 rows the coefficients of factor times (eight s, 16 A s) at one slot, on the five unknowns of this slot.
pub fn add_slot(rows: &mut [Vec<u32>], factor: F11, eight: u32, a: &Matrix, slot: usize) {
    for i in 0..5 {
        let mut unit = [0; 11];
        unit[i] = eight;
        (0..6).for_each(|r| unit[5 + r] = mul(16, a.rows[r][i][slot]));
        let column = factor.times(Ext(unit));
        (0..11).for_each(|t| rows[t][256 * i + slot] = add(rows[t][256 * i + slot], column.0[t]));
    }
}

/// Eleven rows with 1,280 zeros and then the coordinates of y as right sides.
pub fn empty_rows(y: F11) -> Vec<Vec<u32>> {
    y.0.iter().map(|&v| [vec![0; 1280], vec![v]].concat()).collect()
}

/// The 11 equations on the transform of s1 that one value y = <d, c * Sigma> gives, for a known d on the 284 places
/// of a lock key and the transform of c. Each row holds 1,280 coefficients and then the right side.
pub fn lock_rows(public: &Public, d: &[F11], c_hat: &[u32; 256], y: F11) -> Vec<Vec<u32>> {
    let mut rows = empty_rows(y);
    for p in 0..256 {
        add_slot(&mut rows, d[V_E + p].scale(c_hat[p]), 8, &public.stock().a, p);
    }
    rows
}

/// sum_q w_q v_q, place by place.
pub fn mix(w: &[u32], v: &[Vec<F11>]) -> Vec<F11> {
    (0..v[0].len()).map(|p| (0..w.len()).fold(F11::ZERO, |s, q| s.plus(v[q][p].scale(w[q])))).collect()
}

/// s1 from its transform.
pub fn from_transform(hat: &[u32]) -> Vec<u32> {
    let mut out = Vec::new();
    for i in 0..5 {
        let mut p = poly_of(hat, i);
        mldsa::ring::intt(&mut p);
        out.extend_from_slice(&p);
    }
    out
}

/// s1 from the responses psi = xi + 8 c s1 and psi2 = xi + 8 c2 s1 on one nonce, for the transforms of c and c2, or
/// None if c - c2 has no inverse. With psi2 = xi and c2 = 0 it gives s1 from a known nonce.
pub fn from_two(psi: &[u32], c_hat: &[u32; 256], psi2: &[u32], c2_hat: &[u32; 256]) -> Option<Vec<u32>> {
    use gyre_helped::field::sub;
    let d: Vec<u32> = (0..psi.len()).map(|c| sub(psi[c], psi2[c])).collect();
    let mut hat = Vec::new();
    for i in 0..5 {
        let mut p = poly_of(&d, i);
        mldsa::ring::ntt(&mut p);
        for n in 0..256 {
            let by = mul(8, sub(c_hat[n], c2_hat[n]));
            if by == 0 {
                return None;
            }
            hat.push(mul(p[n], inverse(by)));
        }
    }
    Some(from_transform(&hat))
}
