//! A description parts its keys by length alone, so a list that is split at other places gives none.
use rime_earned::Row;
use rime_earned::fixed_set::{Relay, describe, identity_key};

/// The same bytes in the same order, with a double entry at the first place and an empty one at the third.
fn shifted(k: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = k.to_vec();
    (out[0], out[1], out[2]) = ([&k[0][..], &k[1][..]].concat(), k[2].clone(), Vec::new());
    out
}

#[test]
fn a_list_split_at_other_places_gives_no_description() {
    for row in [1, 10].map(|r| Row::find(r).unwrap()) {
        let k: Vec<_> = (1..=row.parties() as u8).map(|i| identity_key(&[i; 32]).unwrap()).collect();
        let passes = |name: &[u8], keys: &[Vec<u8>]| Relay::new(&describe(&row, name, keys)).is_ok();
        assert!(passes(b"group", &k) && passes(&[7; 255], &k), "the controls");
        assert!(!passes(b"group", &shifted(&k)));
        assert!(describe(&row, &[7; 256], &k).is_empty());
        assert!(describe(&row, b"", &vec![k[0].clone(); 256]).is_empty());
    }
}
