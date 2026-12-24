//! A hash table of 32-byte strings, numbered in the order of insertion.

use crate::bytes::{eq, join};
use crate::sha256::sha256;
use alloc::vec;
use alloc::vec::Vec;

/// Item i is chained to the last earlier item of its bucket. Links are indices plus one; 0 ends a chain.
pub struct Table {
    /// A random key for the hash, so that others cannot choose strings that share a bucket.
    pub key: [u8; 32],
    pub items: Vec<[u8; 32]>,
    pub hashes: Vec<u32>,
    pub next: Vec<u32>,
    pub heads: Vec<u32>,
}

pub const MAX_ITEMS: usize = 0x4000_0000;

pub fn new(key: [u8; 32]) -> Table {
    Table { key, items: Vec::new(), hashes: Vec::new(), next: Vec::new(), heads: vec![0; 16] }
}

fn hash(key: &[u8; 32], x: &[u8; 32]) -> u32 {
    let d = sha256(&join(key, x));
    (d[0] as u32) << 24 | (d[1] as u32) << 16 | (d[2] as u32) << 8 | d[3] as u32
}

/// The number of the last item equal to x.
pub fn find(t: &Table, x: &[u8; 32]) -> Option<usize> {
    let mut link = t.heads[hash(&t.key, x) as usize % t.heads.len()] as usize;
    let mut found = false;
    while !found && link != 0 {
        if eq(&t.items[link - 1], x) {
            found = true;
        } else {
            link = t.next[link - 1] as usize;
        }
    }
    if found { Some(link - 1) } else { None }
}

/// The chains for this number of buckets.
fn chains(hashes: &[u32], buckets: usize) -> (Vec<u32>, Vec<u32>) {
    let mut heads = vec![0u32; buckets];
    let mut next = Vec::new();
    let mut i = 0;
    while i < hashes.len() {
        let b = hashes[i] as usize % buckets;
        next.push(heads[b]);
        heads[b] = (i + 1) as u32;
        i += 1;
    }
    (heads, next)
}

/// Appends x. False, with no change, if the table is full.
pub fn push(t: &mut Table, x: &[u8; 32]) -> bool {
    let n = t.items.len();
    if n >= MAX_ITEMS {
        return false;
    }
    if n >= t.heads.len() {
        let (heads, next) = chains(&t.hashes, 2 * n);
        t.heads = heads;
        t.next = next;
    }
    let h = hash(&t.key, x);
    let b = h as usize % t.heads.len();
    t.items.push(*x);
    t.hashes.push(h);
    t.next.push(t.heads[b]);
    t.heads[b] = (n + 1) as u32;
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_the_last() {
        let item = |i: u32| sha256(&i.to_le_bytes());
        let mut t = new([7; 32]);
        for i in 0..1000 {
            assert_eq!(find(&t, &item(i)), None);
            assert!(push(&mut t, &item(i)));
        }
        assert!((0..1000).all(|i| find(&t, &item(i)) == Some(i as usize)));
        push(&mut t, &item(5));
        assert_eq!(find(&t, &item(5)), Some(1000));
    }

    #[test]
    fn the_hash_is_keyed_sha256() {
        for i in 0..50 {
            let (key, x) = (sha256(&[i]), sha256(&[i, i]));
            assert_eq!(hash(&key, &x).to_be_bytes(), sha256(&[key, x].concat())[..4]);
        }
    }

    #[test]
    fn chains_stay_within_their_bucket() {
        let mut t = new([7; 32]);
        (0..100).for_each(|i| assert!(push(&mut t, &[i; 32])));
        let bucket = |i: usize| t.hashes[i] as usize % t.heads.len();
        assert!((0..100).all(|i| t.next[i] == 0 || bucket(t.next[i] as usize - 1) == bucket(i)));
    }
}
