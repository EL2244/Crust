//! Group::read on records that are cut, padded, or name a row that does not exist, each beside a record that reads.
use all_live::{Abort, Group, Pieces, Row};
use harness::seed::fixed;

fn record() -> Vec<u8> {
    let row = Row::find(Pieces::Narrow, 5, 9).unwrap();
    let keys: Vec<Vec<u8>> = (0..9).map(|i| all_live::enrol(&fixed("party", i))).collect();
    all_live::deal(&row, &keys, &fixed("dealer", 0)).unwrap().0
}

fn read(r: &[u8]) -> Result<(), Abort> {
    Group::read(r).map(|_| ())
}

#[test]
fn a_record_of_another_length_is_refused() {
    let r = record();
    assert_eq!(read(&r), Ok(()));
    assert_eq!(read(&r[..r.len() - 1]), Err(Abort::Malformed));
    assert_eq!(read(&r[..2]), Err(Abort::Malformed));
    assert_eq!(read(&[]), Err(Abort::Malformed));
    assert_eq!(read(&[&r[..], &[0]].concat()), Err(Abort::Malformed));
    assert_eq!(read(&[&r[..], &r[r.len() - 32..]].concat()), Err(Abort::Malformed));
}

#[test]
fn a_record_that_names_no_row_is_refused() {
    let r = record();
    let named = |name: [u8; 3]| [&name[..], &r[3..]].concat();
    // The control: the row's own name reads, and so does a row of the other kind at the same size, whose record has
    // the same length.
    assert_eq!(read(&named([1, 5, 9])), Ok(()));
    assert_eq!(read(&named([2, 5, 9])), Ok(()));
    for kind in [0, 3, 255] {
        assert_eq!(read(&named([kind, 5, 9])), Err(Abort::Malformed), "kind {kind}");
    }
    for (t, n) in [(5, 8), (4, 9), (0, 9), (9, 9), (2, 3)] {
        assert_eq!(read(&named([1, t, n])), Err(Abort::Malformed), "{t} of {n}");
    }
}
