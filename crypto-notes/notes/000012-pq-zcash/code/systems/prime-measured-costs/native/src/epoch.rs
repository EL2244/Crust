//! Times the rebuilding of epoch trees from their words.

use crate::recursive_tree::{self, Context};
use crate::sort::EpochSort;
use crate::test_words::TestWords;
use crate::{prime_tree, sync_step, Word};
use std::time::Instant;

/// Blocks in an epoch, and payments in an epoch at ten a second.
pub const BLOCKS: usize = 4096;
pub const PAYMENTS: usize = 750 * BLOCKS;
/// Notes whose nullifiers the wallet looks for.
const NOTES: usize = 16;

#[derive(Clone, Copy, PartialEq)]
pub enum Design {
    Prime,
    Recursive,
}

impl Design {
    /// Words that a payment of four actions adds to the tree.
    pub fn words(self) -> usize {
        match self {
            Design::Prime => 9,
            Design::Recursive => 4,
        }
    }
}

/// The first limb of the root, or of the first top node, and the seconds taken.
pub struct Run {
    pub check: u64,
    pub seconds: f64,
}

const CONTEXT: Context = Context { chain: [1, 2, 3, 4], previous: [0; 4], epoch: 0 };

fn check_prime(built: &prime_tree::Built, asked: &[Word]) -> u64 {
    assert_eq!(built.paths.len(), asked.len());
    assert!(built.paths.iter().zip(asked).all(|(path, x)| sync_step::accepts(&built.root, path, x)));
    built.root[0]
}

fn check_recursive(built: &recursive_tree::Built, asked: &[Word]) -> u64 {
    assert_eq!(built.reads.len(), asked.len());
    assert!(built.reads.iter().zip(asked).all(|(read, x)| CONTEXT.absent(&built.record, read, x)));
    built.top[0][0]
}

/// The words arrive a block at a time. The clock runs while the sorter takes them, and then until
/// the root and the paths are known.
pub fn streamed(design: Design, sorter: &mut EpochSort, zero_bits: u32) -> Run {
    let mut source = TestWords::new(0, zero_bits);
    let asked = TestWords::new(1 << 40, zero_bits).words(NOTES);
    let mut seconds = 0.0;
    for _ in 0..BLOCKS {
        let block = source.words(PAYMENTS / BLOCKS * design.words());
        let clock = Instant::now();
        sorter.push(&block);
        seconds += clock.elapsed().as_secs_f64();
    }
    let clock = Instant::now();
    match design {
        Design::Prime => {
            let built = prime_tree::build(sorter, &asked);
            seconds += clock.elapsed().as_secs_f64();
            Run { check: check_prime(&built, &asked), seconds }
        }
        Design::Recursive => {
            let built = recursive_tree::build(&CONTEXT, sorter, &asked);
            seconds += clock.elapsed().as_secs_f64();
            Run { check: check_recursive(&built, &asked), seconds }
        }
    }
}

/// A comparison sort in place, and one hash call at a time.
pub fn plain(design: Design, zero_bits: u32) -> Run {
    let n = PAYMENTS * design.words();
    let mut source = TestWords::new(0, zero_bits);
    let mut values = Vec::with_capacity(n + 4);
    values.extend((0..n).map(|_| source.word()));
    let asked = TestWords::new(1 << 40, zero_bits).words(NOTES);
    let clock = Instant::now();
    match design {
        Design::Prime => {
            let built = prime_tree::build_plain(values, &asked);
            let seconds = clock.elapsed().as_secs_f64();
            Run { check: check_prime(&built, &asked), seconds }
        }
        Design::Recursive => {
            let built = recursive_tree::build_plain(&CONTEXT, values, &asked);
            let seconds = clock.elapsed().as_secs_f64();
            Run { check: check_recursive(&built, &asked), seconds }
        }
    }
}
