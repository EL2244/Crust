//! A description parts its keys by length alone, so describe takes no key, name or list of another length.
use rime::{Relay, Suite, describe, identity_key};

#[test]
fn a_list_split_at_other_places_gives_no_description() {
    let k: Vec<Vec<u8>> = (1..=5u8).map(|i| identity_key(&[i; 32]).unwrap()).collect();
    let passes =
        |name: &[u8], keys: &[Vec<u8>]| Relay::new(&describe(Suite::Seeded65, false, 3, name, keys)).is_ok();
    assert!(passes(b"group", &k) && passes(&[7; 255], &k), "the controls");
    // Two parties hand in a double key and an empty one, which would move the party between them by one place.
    let shifted = [[&k[0][..], &k[1][..]].concat(), k[2].clone(), vec![], k[3].clone(), k[4].clone()];
    assert!(!passes(b"group", &shifted));
    for at in 0..4 {
        let mut moved = k.clone();
        let last = moved[at].pop().unwrap();
        moved[at + 1].insert(0, last);
        assert!(!passes(b"group", &moved), "one byte moved at place {at}");
    }
    // A name of 256 bytes would wrap its length byte to 0, and a list of 261 keys would wrap its count to 5.
    let long = [&[7; 224][..], &k[0][..32]].concat();
    assert!(describe(Suite::Seeded65, false, 3, &long, &k).is_empty());
    let many: Vec<Vec<u8>> = (0..261).map(|i| k[i % 5].clone()).collect();
    assert!(describe(Suite::Seeded65, false, 3, b"group", &many).is_empty());
}
