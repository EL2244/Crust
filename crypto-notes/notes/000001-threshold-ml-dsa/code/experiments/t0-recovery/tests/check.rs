//! Each condition of the certificate check, on rows that fail it alone, beside a close case that passes.
use t0_recovery::{Certificate, N, Row, TAU};

/// The least weight of a heavy row.
const HEAVY: i64 = 1 << 20;

/// The row a X^i + b X^j, for |a| + |b| odd and at most 49. Further places cancel in pairs.
fn row(a: i8, i: usize, b: i8, j: usize) -> Row {
    let (m, n) = (a.unsigned_abs() as usize, b.unsigned_abs() as usize);
    let mut row = Row { at: [i as u8; TAU], sign: [0; TAU], u: 0 };
    for k in 0..TAU {
        row.sign[k] = if k < m { a.signum() } else { 1 - 2 * (k % 2) as i8 };
    }
    for k in m..m + n {
        (row.at[k], row.sign[k]) = (j as u8, b.signum());
    }
    row
}

/// The rows X^i and -X^i for each i outside skip.
fn axes(skip: &[usize]) -> Vec<Row> {
    (0..N).filter(|i| !skip.contains(i)).flat_map(|i| [row(1, i, 0, i), row(-1, i, 0, i)]).collect()
}

fn certificate(weights: Vec<i64>) -> Certificate {
    Certificate { weights, factor: vec![[0; N]; N] }
}

/// Checks the rows at one weight, and further rows at their own weights, with the factor 0.
fn passes(rows: &[Row], weight: i64, more: &[(Row, i64)]) -> bool {
    let all: Vec<Row> = rows.iter().copied().chain(more.iter().map(|m| m.0)).collect();
    certificate(rows.iter().map(|_| weight).chain(more.iter().map(|m| m.1)).collect()).check(&all)
}

#[test]
fn the_rows_are_as_named() {
    let x = std::array::from_fn(|k| 3 * k as i32 + 1);
    assert_eq!(row(1, 7, 0, 7).residue(&x), -22);
    assert_eq!(row(-1, 7, 0, 7).residue(&x), 22);
    assert_eq!(row(25, 0, -24, 1).residue(&x), 71);
}

#[test]
fn a_direction_with_no_row_is_refused() {
    assert!(passes(&axes(&[]), HEAVY, &[]));
    for i in [0, 7, 255] {
        assert!(!passes(&axes(&[i]), HEAVY, &[]));
    }
}

#[test]
fn a_negative_weight_is_refused() {
    let up = row(1, 7, 0, 7);
    assert!(passes(&axes(&[7]), HEAVY, &[(up, HEAVY), (up.negated(), HEAVY), (up, 0)]));
    assert!(!passes(&axes(&[7]), HEAVY, &[(up, HEAVY), (up, -HEAVY)]));
}

#[test]
fn the_weighted_sum_stays_under_a_quarter_of_heavy() {
    let up = row(1, 0, 0, 0);
    assert!(passes(&axes(&[]), HEAVY, &[(up, HEAVY / 4 - 1)]));
    assert!(!passes(&axes(&[]), HEAVY, &[(up, HEAVY / 4)]));
    // Each coordinate counts: 3/20 and 4/20 of HEAVY, rounded up, have a length above a quarter.
    let (a, b, other) = (3 * HEAVY / 20, 4 * HEAVY / 20, row(-1, 255, 0, 255));
    assert!(passes(&axes(&[]), HEAVY, &[(up, a), (other, b)]));
    assert!(!passes(&axes(&[]), HEAVY, &[(up, a + 1), (other, b + 1)]));
}

#[test]
fn light_rows_do_not_count_in_the_gram_matrix() {
    assert!(passes(&axes(&[]), HEAVY, &[]));
    assert!(!passes(&axes(&[]), HEAVY - 1, &[]));
}

#[test]
fn rows_on_one_line_do_not_span_a_plane() {
    let both = |r: Row| [(r, HEAVY), (r.negated(), HEAVY)];
    let (one, other) = (both(row(25, 0, 24, 1)), both(row(25, 0, -24, 1)));
    assert!(passes(&axes(&[0, 1]), HEAVY, &[one, other].concat()));
    assert!(!passes(&axes(&[0, 1]), HEAVY, &one));
    assert!(!passes(&axes(&[0, 1]), HEAVY, &other));
}

#[test]
fn the_factor_leaves_a_margin_of_one_sixteenth() {
    // Here G = 2 I, so an entry f on the diagonal must keep 2^41 - f^2 >= 2^36.
    let (rows, most) = (axes(&[]), (31i64 << 36).isqrt());
    let mut found = certificate(vec![HEAVY; 2 * N]);
    found.factor[255][255] = most;
    assert!(found.check(&rows));
    found.factor[255][255] = most + 1;
    assert!(!found.check(&rows));
}

#[test]
fn lengths_must_fit() {
    let rows = axes(&[]);
    assert!(certificate(vec![HEAVY; 2 * N]).check(&rows));
    assert!(!certificate(vec![HEAVY; 2 * N + 1]).check(&rows));
    assert!(!Certificate { weights: vec![HEAVY; 2 * N], factor: vec![[0; N]; N - 1] }.check(&rows));
}

#[test]
fn extreme_entries_do_not_overflow() {
    let rows = axes(&[]);
    for v in [i64::MIN, i64::MAX] {
        let mut found = certificate(vec![HEAVY; 2 * N]);
        found.factor[0][0] = v;
        assert!(!found.check(&rows));
        found.factor[0] = [v; N];
        assert!(!found.check(&rows));
    }
    let (up, most) = (row(49, 0, 0, 0), i64::MAX);
    assert!(passes(&rows, HEAVY, &[(up, most), (up.negated(), most)]));
    assert!(!passes(&rows, HEAVY, &[(up, most)]));
}
