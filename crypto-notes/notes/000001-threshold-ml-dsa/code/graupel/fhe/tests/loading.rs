//! A table with a missing, short or out-of-range row is refused.
use graupel_fhe::Evaluator;
use graupel_fhe::table::{Row, RowKind, main_rows};

/// Whether the loader asks for the second row, after the first one came in this form.
fn goes_on(first: impl Fn(&Row) -> Option<[Vec<u32>; 2]>) -> bool {
    let mut asked = 0;
    let loaded = Evaluator::load(&mut |row| {
        asked += 1;
        if asked == 1 { first(row) } else { None }
    });
    assert!(loaded.is_none());
    asked == 2
}

#[test]
fn a_malformed_row_stops_the_loader() {
    let filled = |row: &Row, value: u32, less: usize| vec![value; row.primes.len() * row.count - less];
    let least = *main_rows()[0].primes.iter().min().unwrap() as u32;
    assert!(goes_on(|row| Some([filled(row, least - 1, 0), filled(row, 0, 0)])));
    assert!(!goes_on(|row| Some([filled(row, least, 0), filled(row, 0, 0)])));
    assert!(!goes_on(|row| Some([filled(row, 0, 0), filled(row, 0, 1)])));
    assert!(!goes_on(|_| None));
}

#[test]
fn the_main_rows_end_with_the_seed_the_conjugate_key_and_gamma() {
    let kinds = Vec::from_iter(main_rows().iter().map(|row| row.kind));
    let count = |kind| kinds.iter().filter(|&&other| other == kind).count();
    assert_eq!([RowKind::Seed, RowKind::ConjugateKey, RowKind::Gamma].map(count), [3, 5, 1]);
    assert_eq!((kinds.len(), kinds[47]), (48, RowKind::Gamma));
    let last = [vec![RowKind::Seed; 3], vec![RowKind::ConjugateKey; 5], vec![RowKind::Gamma]].concat();
    assert_eq!(kinds[39..], last[..]);
}
