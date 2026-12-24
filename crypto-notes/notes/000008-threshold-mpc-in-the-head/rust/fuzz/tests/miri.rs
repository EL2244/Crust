//! Single steps that are short enough for `tools/miri.py` of note 000006.

use mqom::{FAST, SecretKey, tree};
use mqom_threshold::KeyShare;
use tf_core::Gf128;

#[global_allocator]
static ALLOCATOR: tf_core::alloc::WipingAllocator = tf_core::alloc::WipingAllocator;

#[test]
fn opening_of_a_tree() {
    let [salt, root, delta] = [1, 2, 3].map(Gf128::new);
    let (seeds, sums) = tree::expand(&FAST, salt, 0, root, delta);
    let side = |height: usize| sums[FAST.depth - 1 - height] ^ delta.times_bit(77 >> height & 1 == 0);
    let mut path: Vec<_> = (0..FAST.depth).map(side).collect();
    let mut opened = tree::expand_except(&FAST, salt, 0, 77, &mut path, true);
    opened[77] = seeds[77];
    assert_eq!(opened, seeds);
}

#[test]
fn key_share() {
    let key = &mqom_threshold::split(&SecretKey::new(&FAST, [1; 32], [2; 32]), 2, 3).unwrap()[0];
    assert_eq!(*KeyShare::from_bytes(&key.to_bytes()).unwrap().to_bytes(), *key.to_bytes());
}
