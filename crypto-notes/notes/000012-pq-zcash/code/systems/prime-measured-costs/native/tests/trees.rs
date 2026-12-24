//! The sort and both epoch trees, against plain definitions and the sync step.

use prime_native::recursive_tree::{self, Context};
use prime_native::sort::{EpochSort, Numeric, Order};
use prime_native::{prime_tree, sync_step, test_words::TestWords, Word};
use prime_rows::history::File;
use sha3::digest::{ExtendableOutput, Update, XofReader};

const SIZES: [usize; 22] = [
    0, 1, 2, 3, 4, 11, 12, 13, 254, 255, 256, 257, 767, 768, 769, 4095, 4096, 4097, 6143, 6144, 6145, 70_000,
];

fn sorter(values: &[Word]) -> EpochSort {
    let mut s = EpochSort::new(values.len());
    values.chunks(1000).for_each(|piece| s.push(piece));
    s
}

#[test]
fn sort_agrees_with_a_comparison_sort() {
    for zero_bits in [0, 5, 11, 20, 33, 44, 50, 63] {
        for n in [0, 1, 5, 1000, 65_535, 65_536, 300_000] {
            let mut values = TestWords::new(7, zero_bits).words(n);
            let mut sorted = Vec::new();
            sorter(&values).drain(&mut |piece| sorted.extend_from_slice(piece));
            values.sort_by(Numeric::compare);
            assert!(sorted == values, "{n} words, {zero_bits} zero bits");
        }
    }
}

#[test]
fn prime_tree_is_the_tree_of_the_toy_chain() {
    for n in SIZES {
        let mut values = TestWords::new(1, 0).words(n);
        if n == 13 {
            values[0] = [u64::MAX; 4];
        }
        let mut asked = TestWords::new(1 << 40, 0).words(5);
        asked.extend(values.iter().skip(1).step_by(n / 4 + 1));
        let built = prime_tree::build(&mut sorter(&values), &asked);
        assert_eq!(built, prime_tree::build_plain(values.clone(), &asked));
        let file = File::new(values, [0; 4], 3, [0; 4]);
        assert_eq!(built.root, file.t.root());
        for (x, path) in asked.iter().zip(&built.paths) {
            let gap = file.gap(x);
            assert!(path.leaf == gap.z && path.up == gap.up);
        }
    }
}

#[test]
fn sync_step_takes_true_gaps_only() {
    let values = TestWords::new(1, 0).words(70_000);
    let absent = TestWords::new(1 << 40, 0).word();
    let built = prime_tree::build(&mut sorter(&values), &[absent, values[9]]);
    assert!(sync_step::accepts(&built.root, &built.paths[0], &absent));
    assert!(!sync_step::accepts(&built.root, &built.paths[1], &values[9]));
    assert!(!sync_step::accepts(&built.root, &built.paths[0], &values[9]));
    for level in [0, 7, 8, 16] {
        let mut path = built.paths[0].clone();
        path.up[level].1[2] ^= 1;
        assert!(!sync_step::accepts(&built.root, &path, &absent));
    }
    let mut wide = built.paths[0].clone();
    wide.leaf[1] = [u64::MAX; 4];
    assert!(!sync_step::accepts(&built.root, &wide, &absent));
}

/// G of the specification, through the sha3 crate.
fn g(key: &Word, block: &[Word], number: u64, domain: u8) -> Word {
    let mut h = sha3::TurboShake128::from_core(sha3::TurboShake128Core::new(domain));
    key.iter().chain(block.as_flattened()).for_each(|limb| h.update(&limb.to_le_bytes()));
    h.update(&number.to_le_bytes()[..7]);
    let mut out = [0; 32];
    h.finalize_xof().read(&mut out);
    std::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Node a of level l, as the specification defines it.
fn node(chain: &Word, z: &[Word], l: u32, a: usize) -> Word {
    let last_leaf = (z.len() - 1) / 3;
    let word = |i: usize| z.get(i).copied().unwrap_or([u64::MAX; 4]);
    if a * 4usize.pow(l) > last_leaf {
        [0; 4]
    } else if l == 0 {
        g(chain, &[0, 1, 2, 3].map(|i| word(3 * a + i)), 4 << 48, 0x2b)
    } else {
        g(chain, &[0, 1, 2, 3].map(|i| node(chain, z, l - 1, 4 * a + i)), 5 << 48, 0x2b)
    }
}

#[test]
fn recursive_tree_is_the_tree_of_the_specification() {
    let context = Context { chain: [1, 2, 3, 4], previous: [5, 6, 7, 8], epoch: 9 };
    for n in SIZES.into_iter().chain([3071, 3072, 3073]) {
        let values = TestWords::new(1, 0).words(n);
        let absent = TestWords::new(1 << 40, 0).words(5);
        let present: Vec<Word> = values.iter().step_by(n / 4 + 1).copied().collect();
        let asked = [&absent[..], &present].concat();
        let built = recursive_tree::build(&context, &mut sorter(&values), &asked);
        assert_eq!(built, recursive_tree::build_plain(&context, values.clone(), &asked));
        let mut z = [vec![[0; 4]], values].concat();
        z.sort_by(Numeric::compare);
        let level = (0..).find(|l| n / 3 < 4usize.pow(l + 1)).unwrap();
        let top = [0, 1, 2, 3].map(|a| node(&context.chain, &z, level, a));
        assert_eq!(built.record, g(&context.previous, &top, 9 + (9 << 24), 0x2c));
        for (i, (x, read)) in asked.iter().zip(&built.reads).enumerate() {
            assert_eq!(context.absent(&built.record, read, x), i < absent.len());
            let mut damaged = read.clone();
            damaged.blocks.last_mut().unwrap()[3][0] ^= 1;
            assert!(!context.absent(&built.record, &damaged, x));
        }
    }
}
