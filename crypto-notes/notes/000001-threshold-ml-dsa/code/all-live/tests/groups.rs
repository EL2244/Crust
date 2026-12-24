//! A session keeps to the group under which it began, and the dealer gives no two places one key.
#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

use all_live::{Abort, Pieces, Row, Session};
use harness::Meter;
use harness::seed::{Seeds, fixed};

#[test]
fn a_session_refuses_another_group_of_the_same_size() {
    let (g, parties) =
        demo::keygen(&mut Meter::new(9), Pieces::Narrow, 5, 9, Seeds::Fixed("one group")).unwrap();
    let (other, _) =
        demo::keygen(&mut Meter::new(9), Pieces::Stock, 5, 9, Seeds::Fixed("other group")).unwrap();
    let (same_row, _) =
        demo::keygen(&mut Meter::new(9), Pieces::Narrow, 5, 9, Seeds::Fixed("same_row group")).unwrap();
    let (states, values): (Vec<_>, Vec<_>) =
        parties.iter().map(|p| p.commit(&[9; 32], &fixed("fresh", 0)).unwrap()).unzip();
    let mut s = Session::committed(&g, &[9; 32], &values).unwrap();
    assert_eq!(s.reveal(&other, b"", b"m"), Err(Abort::Refused));
    assert_eq!(s.reveal(&same_row, b"", b"m"), Err(Abort::Refused));
    let request = s.reveal(&g, b"", b"m").unwrap();
    let seeds: Vec<Vec<u8>> =
        parties.iter().zip(states).map(|(p, c)| p.reveal(c, &request, b"", b"m").unwrap().1).collect();
    assert_eq!(s.revealed(&other, &seeds), Err(Abort::Refused));
    assert_eq!(s.revealed(&same_row, &seeds), Err(Abort::Refused));
    // The control: the session's own group goes on.
    assert!(s.revealed(&g, &seeds).is_ok());
}

#[test]
fn the_dealer_refuses_a_key_that_repeats() {
    let row = Row::find(Pieces::Stock, 3, 5).unwrap();
    let seeds: Vec<[u8; 64]> = (0..5).map(|i| fixed("holder", i)).collect();
    let mut keys: Vec<Vec<u8>> = seeds.iter().map(all_live::enrol).collect();
    // The control: five different keys are dealt to.
    assert!(all_live::deal(&row, &keys, &fixed("dealer", 0)).is_ok());
    // Either place may have copied the other, so a repeat names nobody.
    keys[3] = keys[1].clone();
    assert_eq!(all_live::deal(&row, &keys, &fixed("dealer", 0)).err(), Some(Abort::Nobody));
    keys[3] = keys[4].clone();
    assert_eq!(all_live::deal(&row, &keys, &fixed("dealer", 0)).err(), Some(Abort::Nobody));
    // A key that fails its check names its place.
    keys[2][..2].fill(255);
    assert_eq!(all_live::deal(&row, &keys, &fixed("dealer", 0)).err(), Some(Abort::Party(3)));
}
