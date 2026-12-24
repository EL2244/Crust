//! Tests of admission against determinants in floats.
#![allow(missing_docs)]
use super::*;
use crate::cholesky::units::ln_det;
use crate::spectrum::Sparse;
use crate::units::{OnRow, challenge, places};

/// Half the logarithm of det(I - 2 S (chi Q - theta) S), from whole matrices in floats.
fn ln_product(row: &Row, c: &Sparse, set: &Places) -> Option<f64> {
    let part = |a: u64, x: u64, b: &dyn Fn(usize) -> u64| {
        let mut m = vec![0.0; 256 * 256];
        for i in 0..256 {
            let (w, r) = (row.chi as f64 * (b(i) * x) as f64 / 2f64.powi(59), c.row(i as u8));
            let at: Vec<usize> = (0..256).filter(|&u| r[u] != 0).collect();
            for &u in &at {
                for &v in &at {
                    m[256 * u + v] -= w * f64::from(r[u] * r[v]);
                }
            }
            m[257 * i] += 1.0 + a as f64 / 32768.0;
        }
        ln_det(&m, 256)
    };
    let mut sum = row.l1() as f64 * part(row.a1, row.x1, &|_| row.b1)?;
    sum += part(row.a2, row.x2, &|_| row.bw)?;
    for r in 0..row.scored() {
        let inside = &set.at[set.m * r..set.m * (r + 1)];
        sum += part(row.a2, row.x2, &|i| if inside.contains(&(i as u8)) { row.bb } else { row.ba })?;
    }
    Some(sum / 2.0)
}

fn the_product_lies_just_under_the_determinant(mut row: Row) {
    let tables = Tables::new();
    {
        for n in 0..2 {
            let (c, set) = (Sparse::of(&challenge(&row, n)), places(&row, n));
            let spec = c.spectrum(&tables);
            let r = Admit::new(&row).product(&tables, &spec, &set).unwrap();
            let found = (r.v as f64).ln()
                + (r.x - (6144 * row.both() + 30 * row.refined()) as i64) as f64 * 2f64.ln();
            let want = ln_product(&row, &c, &set).unwrap();
            assert!(found <= want && found > want - 0.05, "{found} {want}");
            // A floor just under the product admits, and a floor at the true value refuses.
            row.fe = (16.0 - found / 2f64.ln()) as u32;
            row.fm = (found.exp() * 2f64.powi(row.fe as i32)) as u64;
            assert!(Admit::new(&row).admits(&tables, &spec, &set));
            row.fm = (want.exp() * 2f64.powi(row.fe as i32)) as u64 + 1;
            assert!(!Admit::new(&row).admits(&tables, &spec, &set));
        }
    }
}

fn a_factor_that_is_not_positive_refuses(mut row: Row) {
    let tables = Tables::new();
    let (spec, set) = (Sparse::of(&challenge(&row, 0)).spectrum(&tables), places(&row, 0));
    (row.fm, row.fe) = (1, 4000);
    assert!(Admit::new(&row).admits(&tables, &spec, &set));
    row.chi = over(row.b1 * row.x1, row.a1, &spec);
    assert!(!Admit::new(&row).admits(&tables, &spec, &set));
}

/// The least chi at which al - be S is not positive at the peak, for the weight b R and the tilt a.
fn over(weight: u64, a: u64, spec: &[u32; ROOTS]) -> u64 {
    let al = (1u128 << 48) + (u128::from(a) << 33);
    ((al << 19) / (u128::from(weight) * u128::from(*spec.iter().max().unwrap()))) as u64 + 1
}
/// The product of line 5 and the verdict.
fn margin(row: &Row, spec: &[u32; ROOTS], set: &Places) -> Option<(u64, i64, bool)> {
    let (admit, tables) = (Admit::new(row), Tables::new());
    admit.product(&tables, spec, set).map(|r| (r.v, r.x, admit.admits(&tables, spec, set)))
}

fn row_0_must_be_positive_at_its_own_weight(mut row: Row) {
    let (spec, set) = (Sparse::of(&challenge(&row, 1)).spectrum(&Tables::new()), places(&row, 1));
    let before = margin(&row, &spec, &set).unwrap();
    row.bw += 1;
    assert!(margin(&row, &spec, &set).unwrap() != before);
    row.bw *= over(row.bw * row.x2, row.a2, &spec).div_ceil(row.chi);
    assert!(margin(&row, &spec, &set).is_none());
}

fn the_second_part_must_be_positive_and_the_gains_sum_to_less_than_their_bound(mut row: Row) {
    let (spec, set) = (Sparse::of(&challenge(&row, 1)).spectrum(&Tables::new()), places(&row, 1));
    assert!(margin(&row, &spec, &set).is_some());
    (row.x2, row.bw) = (row.x2 * over(row.ba * row.x2, row.a2, &spec).div_ceil(row.chi), 1);
    row.bb = row.ba + 1;
    assert!(margin(&row, &spec, &set).is_none());
    // 127 gains of 2^24, and one of 2^24 or one less.
    let (mut spec, mut y0) = ([1; ROOTS], [1; ROOTS]);
    assert!(gains(1, &spec, &y0).is_none());
    (spec[5], y0[5]) = ((1 << 24) - 1, 1 << 24);
    assert!(gains(1, &spec, &y0).is_some());
}

fn products_compare_exactly(_row: Row) {
    assert!(reaches(1 << 62, -62, 1, 0) && !reaches((1 << 63) - 1, -63, 1, 0));
    assert!(reaches(3 << 61, -61, 3, 0) && !reaches((3 << 61) - 1, -61, 3, 0));
}

fn the_margin_stands_and_the_first_part_must_be_positive_too(mut row: Row) {
    assert_eq!(matrix(&[0; 256], &[0, 1]), [(1 << 60) - (2 << 36), 0, 0, (1 << 60) - (2 << 36)]);
    let tables = Tables::new();
    let (spec, set) = (Sparse::of(&challenge(&row, 1)).spectrum(&tables), places(&row, 1));
    assert!(Admit::new(&row).product(&tables, &spec, &set).is_some());
    row.x1 *= over(row.b1 * row.x1, row.a1, &spec).div_ceil(row.chi);
    assert!(Admit::new(&row).product(&tables, &spec, &set).is_none());
}

pub const ALL: &[(&str, OnRow)] = &[
    ("the_product_lies_just_under_the_determinant", the_product_lies_just_under_the_determinant),
    ("a_factor_that_is_not_positive_refuses", a_factor_that_is_not_positive_refuses),
    ("row_0_must_be_positive_at_its_own_weight", row_0_must_be_positive_at_its_own_weight),
    (
        "the_second_part_must_be_positive_and_the_gains_sum_to_less_than_their_bound",
        the_second_part_must_be_positive_and_the_gains_sum_to_less_than_their_bound,
    ),
    ("products_compare_exactly", products_compare_exactly),
    (
        "the_margin_stands_and_the_first_part_must_be_positive_too",
        the_margin_stands_and_the_first_part_must_be_positive_too,
    ),
];
