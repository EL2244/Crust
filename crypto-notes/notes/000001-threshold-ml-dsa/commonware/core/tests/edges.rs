//! Values at the ends of their ranges.

use chain_core::{NONE, SIGNATURE, header::Header, list, vote};

#[test]
fn each_byte_of_a_height_is_read_in_its_place() {
    let height = 0x0102_0304_0506_0708;
    let header = Header { height, parent: NONE, domain: NONE, next: NONE, body: NONE };
    assert_eq!(Header::decode(&header.encode()).unwrap().height, height);
}

#[test]
fn each_byte_of_an_index_is_signed_in_its_place() {
    assert_eq!(vote::message(&NONE, 0x0102_0304, b"")[61..], [1, 2, 3, 4]);
}

#[test]
fn a_list_can_keep_all_its_signers() {
    let whole = [list::encode_head(10, &[1, 4, 9]).unwrap(), vec![7; 3 * SIGNATURE]].concat();
    assert_eq!(list::shorten(10, 3, 3, &whole), Some(whole));
}
