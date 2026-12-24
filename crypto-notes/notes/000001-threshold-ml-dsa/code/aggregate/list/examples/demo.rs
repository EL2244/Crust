//! Checks a list of 67 signatures, and names a false one.
#[path = "../tests/common/mod.rs"]
mod common;

use aggregate_list::{check, check_from_bytes, expand};

fn main() {
    let mut list = common::List::new(67, true);
    let keys = expand(&list.key_bytes()).unwrap();
    let keys: Vec<_> = keys.iter().collect();
    assert_eq!(check(&keys, &list.signed()), Ok(()));
    list.signatures[40][100] ^= 1;
    assert_eq!(check(&keys, &list.signed()), Err(40));
    assert_eq!(check_from_bytes(&list.key_bytes(), &list.signed()), Err(40));
    println!("67 signatures pass, and after one change signature 40 is named");
}
