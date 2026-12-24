//! A description parts its keys by length alone, so a list that is split at other places gives none.
use pingo::{keygen, params};

/// The same bytes in the same order, with a double entry at the first place and an empty one at the third.
fn shifted(k: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = k.to_vec();
    (out[0], out[1], out[2]) = ([&k[0][..], &k[1][..]].concat(), k[2].clone(), Vec::new());
    out
}

#[test]
fn a_list_split_at_other_places_gives_no_description() {
    let row = params::ROWS[0];
    let k: Vec<_> = (0..row.n as u8).map(|i| keygen::enrol(&[i; 64])).collect();
    assert!(keygen::describe(&row, &k).is_ok(), "the control");
    assert!(keygen::describe(&row, &shifted(&k)).is_err());
}
