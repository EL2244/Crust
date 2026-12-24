//! The late form: both programs on the grid.
use super::*;
use glaze_joined::form::{BOUND, Form, LATE};
use glaze_joined::rows::{RESPONSE_PRIME, ROWS};
use glaze_joined::wire::prime;

fn formed(kind: u8, rows: &[u8]) -> Class {
    Class::new(&List::formed(Form { kind, level: 192 }, rows, &[]).unwrap()).unwrap()
}

fn residue(x: &[Int]) -> Vec<Int> {
    x.iter().map(|p| p.map(|v| prime::centre(v.rem_euclid(RESPONSE_PRIME) as u32))).collect()
}

#[test]
fn both_programs_give_the_written_rest_on_draws_that_are_64_times_as_wide() {
    for row in [201, 211] {
        let (c, plain) = (formed(LATE, &[row]), formed(BOUND, &[row]));
        let (bytes, set) = (seeds(&c, row), 0b1110001111);
        let source = Source::new(&c, &[1; 64], &[2; 64], 3);
        let (made, want) = (direct(&source, &bytes, &[set], &Three).unwrap(), written(&source, &bytes, set));
        assert!(made.share(0) == residue(&want[0]) && made.rest(0) == want[1]);
        assert!(made.totals.carried[..c.polys()] == want[2] && agree(&c, 3, &bytes, 1, &Three));
        let square = |x: &[Int]| x.iter().flatten().map(|&v| (v * v) as f64).sum::<f64>();
        let whole = direct(&Source::new(&plain, &[1; 64], &[2; 64], 3), &bytes, &[set], &Three).unwrap();
        assert!((square(made.rest(0)) / square(whole.rest(0)) / 4096.0 - 1.0).abs() < 0.1);
        assert!(passes(&c, 7, made.rest(0)) && passes(&plain, 7, whole.rest(0)));
        assert!(!passes(&c, 7, whole.rest(0)) && !passes(&plain, 7, made.rest(0)));
        let wide = wide::all(&source, &bytes, &Alone).unwrap();
        assert!(*wide.slices[5][0] == *all(&source, &bytes, &Three).unwrap().slices[5][0]);
        assert_eq!(wide::all(&source, &bytes, &Idle).err(), Some(Abort::Refused));
    }
}

/// Each row of a list reads its own numbers, at its own size.
#[test]
fn each_row_reads_its_own_numbers() {
    let (c, asked) = (formed(LATE, &[202, 204]), [0x1fff, 0x7ffff]);
    let made = direct(&Source::new(&c, &[1; 64], &[2; 64], 3), &seeds(&c, 2), &asked, &Three).unwrap();
    assert!(check(&c, &asked, &made, &Three).is_ok());
    assert!(!passes(&c, 19, made.rest(0)) && !passes(&c, 13, made.rest(1)));
}

/// Each draw takes the largest size on ML-DSA-65. Where all 19 parties sign, the sum of a level then passes 32 bits.
#[test]
fn both_programs_are_exact_on_the_largest_values() {
    for (row, size) in [(212, 13), (204, 19)] {
        let mut c = formed(LATE, &[row]);
        c.fill = -202_200;
        let (w, bytes, mut y) = (c.table(size), seeds(&c, 1), 0i128);
        for a in 0..7 {
            for j in 0..w[a].len() {
                let count = sets::choose(19 - size, j) * sets::choose(size - 1, a - j);
                y += count as i128 * w[a][j] as i128 * c.fill as i128;
            }
        }
        let source = Source::new(&c, &[1; 64], &[2; 64], 0);
        let made = direct(&source, &bytes, &[(1 << size) - 1], &Alone).unwrap();
        assert!(made.rest(0).iter().flatten().all(|&x| x as i128 == -(((1 << 29) - y) >> 30)));
        assert!(size == 19 || agree(&c, 0, &bytes, 9000, &Three));
    }
}

/// The word sizes, for all values that the sampler can return.
#[test]
fn each_class_keeps_its_words() {
    let mut count = 0;
    for row in ROWS.iter().map(|r| r.core).filter(|r| r.n > r.t) {
        let c = formed(LATE, &[row.number]);
        let (w, mut y) = (c.table(row.signers), 0u128);
        let top = |a: usize| wide::most(c.levels[a][0].max(c.levels[a][1]), 16) as u128;
        for a in 0..c.m() {
            c.shape(c.levels[a]);
            assert!(top(a) < 1 << 19);
            for j in 0..w[a].len() {
                let count = sets::choose(row.n - row.signers, j) * sets::choose(row.signers - 1, a - j);
                y += count as u128 * w[a][j].unsigned_abs() as u128 * top(a);
            }
        }
        let pieces = top(c.m() - 1) * sets::choose(row.n - 1, c.m() - 1) as u128;
        assert!(y < 1 << 60 && pieces * (c.scale() as u128) < 1 << 47);
        assert!(c.centre.is_none_or(|v| c.shape(v).blocks() > 0 && wide::most(v[0], 16) < 1 << 19));
        assert!(list::row(row.number).is_none() || wide::short(&formed(BOUND, &[row.number])));
        assert_eq!(wide::short(&c), row.format.k() == 8 || row.n == 10);
        count += 1;
    }
    assert_eq!(count, 13);
    // 12 deviations of 10, and of 2,349 on seven levels.
    assert_eq!((wide::most(100, 1), wide::most(1347 << 16, 16)), (128, 28_187 + 896));
}
