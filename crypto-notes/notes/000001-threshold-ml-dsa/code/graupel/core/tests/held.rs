//! The count of the bytes that a value holds, and what a prepared batch holds on the engine in the clear.
mod common;
#[path = "common/held.rs"]
mod held;

use common::clear::{self, Clear};
use graupel::commit::{COMMITMENT, OPENER};
use graupel::dealer::deal_with;
use graupel::engine::NONCE;
use graupel::fips::{LEN_K, LEN_L};
use graupel::table::Table;
use graupel_fhe::ATTEMPTS;
use graupel_fhe::opening::{DEGREE, LIMBS};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use held::{Counting, held, held_by_last};
use std::sync::Arc;

#[global_allocator]
static COUNTING: Counting = Counting;

#[test]
fn a_value_holds_itself_and_its_heap() {
    assert_eq!([held(7u32), held(vec![1u8; 1_000]), held(vec![0u64; 1_000])], [4, 1_024, 8_024]);
    let mut grown = Vec::<u8>::with_capacity(10);
    grown.reserve_exact(500);
    assert_eq!(held(grown), 524);
    // A drop that allocates frees no more than the value held.
    struct Busy;
    impl Drop for Busy {
        fn drop(&mut self) {
            let mut scratch = std::hint::black_box(vec![1u8; 100]);
            scratch.reserve_exact(300);
            drop((std::hint::black_box(scratch), std::hint::black_box(vec![0u8; 50])));
        }
    }
    assert_eq!(held(Busy), 0);
}

#[test]
fn a_shared_part_counts_at_the_last_holder() {
    let shared = Arc::new([0u8; 1_000]);
    assert_eq!(held(shared.clone()), 8);
    assert_eq!(held_by_last(vec![shared.clone(), shared]), 8 + 16 + 1_000);
}

#[test]
fn a_batch_holds_its_attempts_and_a_weighted_share() {
    let dealt = deal_with(2, 3, &fixed("graupel/held", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    let batch = |signers: &[u8], blocks| {
        let seeds = Seeds::Fixed("graupel/held");
        held_by_last(
            common::prepare(&mut Meter::new(3), &dealt, &table, signers, blocks, seeds, 0).unwrap().parties,
        )
    };
    // The nonce in the clear stands for the ciphertexts, beside y, the opener, two commitments and the sum.
    let attempt = 8 * NONCE + 8 * LEN_L + OPENER + 2 * COMMITMENT + 8 * LEN_K;
    let (one, block) = (batch(&[1, 3], 1), batch(&[1, 3], 2) - batch(&[1, 3], 1));
    let fixed = size_of::<clear::Attempt>();
    assert!((ATTEMPTS * (attempt + fixed)..ATTEMPTS * (attempt + fixed + 128)).contains(&block), "{block}");
    let share = 4 * LIMBS * DEGREE;
    assert!((share..share + 100_000).contains(&(one - block)), "{one}");
    // A further signer adds a commitment for each attempt, a pair key and its number in two lists.
    assert_eq!(batch(&[1, 2, 3], 1) - one, ATTEMPTS * COMMITMENT + 32 + 2);
}
