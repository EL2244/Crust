//! A deal that runs again on the same bytes gives another key to another list or row.
use all_live::{Group, Pieces, Row, Signer};
use harness::seed::fixed;
use mldsa::Xof;

fn keys(seeds: &[[u8; 64]]) -> Vec<Vec<u8>> {
    seeds.iter().map(all_live::enrol).collect()
}

fn seeds(label: &str, n: u64) -> Vec<[u8; 64]> {
    (0..n).map(|i| fixed(label, i)).collect()
}

/// What a party finds in its parcel: its piece, then its keys.
fn open(seed: &[u8; 64], parcel: &[u8], n: usize) -> Vec<u8> {
    let shared = kem::decapsulate(kem::Set::MlKem1024, seed, &parcel[..1568]).unwrap();
    let mut pad = vec![0; 1408 + 32 * n];
    Xof::labelled(b"all-live/parcel-pad").with(&shared[..]).finish().squeeze(&mut pad);
    pad.iter().zip(&parcel[1568..]).map(|(a, b)| a ^ b).collect()
}

/// Six corrupt parties of ten hold places 1 to 6 in a deal that is dropped, and places 5 to 10 in the next. They write a
/// record with the head of the key in use and the digests of parcels that they can open.
#[test]
fn parcels_of_a_dropped_deal_do_not_load_under_the_next_key() {
    let row = Row::find(Pieces::Narrow, 7, 10).unwrap();
    let (one, two) = (seeds("first", 10), seeds("second", 10));
    let (dropped, old) = all_live::deal(&row, &keys(&one), &fixed("dealer", 1)).unwrap();
    let (record, new) = all_live::deal(&row, &keys(&two), &fixed("dealer", 1)).unwrap();
    assert_ne!(Group::read(&dropped).unwrap().public_key(), Group::read(&record).unwrap().public_key());
    let mixed = |head: &[u8]| {
        let mut out = head[..head.len() - 320].to_vec();
        for i in 0..10 {
            let parcel = if i < 4 { &old[i] } else { &new[i] };
            out.extend(Xof::labelled(b"all-live/parcel").with(&parcel[..parcel.len() - 32]).digest32());
        }
        out
    };
    // They hold the lasting keys of these places, so they form the tag on their record.
    let loads = |head: &[u8], i: usize| {
        let (record, at) = (mixed(head), 1408 + 32 * i);
        let gid = Xof::labelled(b"all-live/group").with(&record).digest64();
        let lasting = &open(&one[i], &old[i], 10)[at..at + 32];
        let tag = Xof::labelled(b"all-live/record-tag").with(lasting);
        let tag = tag.with(&(i as u16 + 1).to_le_bytes()).with(&gid).digest32();
        let parcel = [&old[i][..old[i].len() - 32], &tag].concat();
        Signer::load(&one[i], i as u16 + 1, &record, &parcel).is_ok()
    };
    // The control: under the head of their own deal these parcels load.
    assert!((0..4).all(|i| loads(&dropped, i) && !loads(&record, i)));
}

#[test]
fn a_deal_reads_each_key_its_place_and_the_row() {
    let deal = |t, n, seeds: &[[u8; 64]]| {
        let row = Row::find(Pieces::Narrow, t, n).unwrap();
        let parcels = all_live::deal(&row, &keys(seeds), &fixed("dealer", 1)).unwrap().1;
        open(&seeds[0], &parcels[0], n.into())
    };
    let list = seeds("list", 9);
    let first = deal(5, 9, &list);
    assert_eq!(first, deal(5, 9, &list), "the control");
    let mut last = list.clone();
    last[8] = fixed("other", 0);
    let mut swapped = list.clone();
    swapped.swap(3, 4);
    let apart = |other: &[u8]| first[1408..].chunks(32).zip(other[1408..].chunks(32)).all(|(a, b)| a != b);
    for other in [deal(5, 9, &last), deal(5, 9, &swapped)] {
        assert!(first[..640] != other[..640] && apart(&other));
    }
    // Two rows for one list: the pieces differ in form, and the keys of the pairs must differ too.
    let stock = all_live::deal(&Row::find(Pieces::Stock, 5, 9).unwrap(), &keys(&list), &fixed("dealer", 1));
    assert!(apart(&open(&list[0], &stock.unwrap().1[0], 9)));
}
