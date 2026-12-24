//! A certified Cholesky factor of a public matrix.

/// The sum of a[l] b[l], for rows whose squares sum to at most 2^60.
#[inline(always)]
fn inner(a: &[i32], b: &[i32]) -> i64 {
    let mut sum = 0i64;
    for l in 0..a.len() {
        sum = sum.wrapping_add(i64::from(a[l]).wrapping_mul(i64::from(b[l])));
    }
    sum
}

/// Writes row i of the factor from row i of the matrix and the rows above, and says whether it is in range.
fn next_row(a: &[i64], i: usize, n: usize, above: &[i32], row: &mut [i32]) -> bool {
    let (mut norm, mut fine, mut j) = (0i64, true, 0);
    while fine && j < i {
        let v = (a[j] - inner(&row[..j], &above[n * j..n * j + j])) / i64::from(above[n * j + j]);
        fine = v.unsigned_abs() <= 1 << 30;
        if fine {
            row[j] = v as i32;
            norm += v * v;
            fine = norm <= 1 << 60;
        }
        j += 1;
    }
    if fine && a[i] - norm >= 1 << 40 {
        row[i] = ((a[i] - norm) as u64).isqrt() as i32;
        true
    } else {
        false
    }
}

/// Factor: the diagonal of a triangular L with A + n 2^30 I above L L^T. The matrix has n rows of n entries, of which
/// those on and below the diagonal are read. They have size at most 2^60, and a negative diagonal at most 2^61.
pub(crate) fn factor(a: &[i64], n: usize) -> Option<Vec<u64>> {
    let (mut l, mut diagonal, mut row) = (vec![0i32; n * n], Vec::with_capacity(n), vec![0i32; n]);
    let (mut fine, mut i) = (true, 0);
    while fine && i < n {
        fine = next_row(&a[n * i..n * (i + 1)], i, n, &l, &mut row);
        l[n * i..n * (i + 1)].copy_from_slice(&row);
        diagonal.push(row[i] as u64);
        i += 1;
    }
    if fine { Some(diagonal) } else { None }
}

#[cfg(feature = "trial-rows")]
pub mod units;
