//! The two forms of the statement's hashes and of the test on addresses agree.

use super::*;
use crate::mldsa::Shake256;

#[test]
fn the_forms_hash_alike() {
    let list: Vec<[u8; 1952]> = (0..70u8).map(|i| Shake256::new(&[&[i]]).bytes()).collect();
    let held = Held::hold(&list, &Serial).unwrap();
    let texts: Vec<&[u8]> = (0..70).map(|i| &list[i][..5 * i]).collect();
    let indices: Vec<usize> = (0..70).filter(|i| i % 23 != 1).collect();
    for messages in [Messages::One(b"m"), Messages::ByIndex(&texts)] {
        let mu = plain::representatives(&Serial, &held, &indices, &messages);
        assert_eq!(mu, quick::representatives(&Serial, &held, &indices, &messages));
        let w1: Vec<[u8; W1_BYTES]> = mu.iter().map(|m| Shake256::new(&[m]).bytes()).collect();
        assert_eq!(plain::challenges(&Serial, &mu, &w1), quick::challenges(&Serial, &mu, &w1))
    }
    for (a, b) in (0..6).flat_map(|a| (0..6).map(move |b| (a, b))) {
        let mut addresses = alloc::vec![5, 1, 4, 2, 9, 3];
        addresses[a] = addresses[b];
        assert_eq!([plain::apart(addresses.clone()), quick::apart(addresses)], [a == b; 2])
    }
}
