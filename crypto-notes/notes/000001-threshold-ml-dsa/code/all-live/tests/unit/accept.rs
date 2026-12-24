//! The integer rule against exact arithmetic. The moments that each table matches, and those of accepted responses,
//! are tested in tests/unit/signer.rs.
use super::*;
use crate::params::Pieces;
use harness::seed::fixed;
use num_bigint::BigInt;

const ROWS: [(Pieces, u16, u16); 9] = [
    (Pieces::Narrow, 5, 9),
    (Pieces::Narrow, 7, 10),
    (Pieces::Narrow, 11, 15),
    (Pieces::Narrow, 13, 19),
    (Pieces::Narrow, 17, 25),
    (Pieces::Stock, 3, 5),
    (Pieces::Stock, 4, 7),
    (Pieces::Stock, 5, 9),
    (Pieces::Stock, 7, 10),
];

/// The row with a table that gives the number of each cell.
fn numbered(kind: Pieces, t: u16, n: u16) -> Row {
    let mut row = Row::find(kind, t, n).unwrap();
    row.table = (0..row.table.len() as u64).collect();
    row
}

/// The number of edges that the score reaches, on integers of any size.
fn exact_cell(row: &Row, p: i64, s: i64, pad: i64) -> u64 {
    let (z, b, m, d) = (32 * row.variance as i128, row.bound as i128, row.cells as i128, DENOMINATOR as i128);
    let left = BigInt::from(pad) * pad.abs() * (b * b * z - d * d * s as i128) * (z * m * m);
    let gap = |j: i128| (j - 10 * m) * b * z - m * d * p as i128;
    (0..=20 * m).filter(|&j| left >= BigInt::from(PAD_VARIANCE) * gap(j) * gap(j).abs()).count() as u64
}

fn words(label: &str, index: u64) -> [i64; 4] {
    let b: [u8; 32] = fixed(label, index);
    std::array::from_fn(|k| i64::from_le_bytes(b[8 * k..8 * k + 8].try_into().unwrap()))
}

#[test]
fn the_cell_is_exact_at_edges_and_at_the_ends_of_the_ranges() {
    for (kind, t, n) in ROWS {
        let row = numbered(kind, t, n);
        let (z, b, m) = (32.0 * row.variance as f64, row.bound as f64 / 1e4, row.cells as f64);
        let mut moved = 0;
        for case in 0..60 {
            let w = words("edges", case);
            let s = (w[0].unsigned_abs() % (b * b * z) as u64) as i64;
            let pad = if case % 10 == 0 { 0 } else { w[1] >> (12 + case % 12) };
            // The value of p that puts the score nearest to an edge, then its neighbours.
            let edge = (w[2].unsigned_abs() % (20 * row.cells + 1)) as f64 / m - 10.0;
            let at =
                z * (edge * b - (b * b - s as f64 / z).sqrt() * pad as f64 / (PAD_VARIANCE as f64).sqrt());
            let cells: Vec<u64> = (-2..=2).map(|e| entry(&row, at as i64 + e, s, pad)).collect();
            let wanted: Vec<u64> = (-2..=2).map(|e| exact_cell(&row, at as i64 + e, s, pad)).collect();
            assert_eq!(cells, wanted);
            moved += usize::from(cells[0] != cells[4]);
            for p in [w[3] >> 21, -(1 << 43) + 1, (1 << 43) - 1] {
                assert_eq!(entry(&row, p, s, pad), exact_cell(&row, p, s, pad));
            }
        }
        // The cases do meet edges.
        assert!(moved > 50);
        assert_eq!((entry(&row, 0, 1, 0), entry(&row, -1, 1, 0)), (10 * row.cells + 1, 10 * row.cells));
    }
}

#[test]
fn a_score_on_an_edge_lies_in_the_upper_cell() {
    // At these numbers the root is 5 times the pad's deviation, so p = -pad / 2000 puts the score on the edge 0.
    let mut row = numbered(Pieces::Narrow, 5, 9);
    (row.variance, row.bound) = (1_342_095_365, 5_272);
    let cell = |p: i64, pad: i64| entry(&row, p, 11_035_921_768, pad);
    assert_eq!((cell(1, -2000), cell(1, -2001), cell(-1, 2000), cell(-1, 1999)), (201, 200, 201, 200));
}

#[test]
fn the_coin_meets_both_ends_of_the_table() {
    assert_eq!((accept(1 << 63, u64::MAX), accept(1 << 63, 0)), (1, 1));
    assert_eq!((accept(0, u64::MAX), accept(0, 0)), (0, 0));
    assert_eq!((accept(5, 9), accept(5, 10)), (1, 0));
}
