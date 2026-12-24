//! A signer frees no block of the heap with a run of 8 painted bytes of the stack, in a block or at the drop of its
//! ready block, which goes into a box, so that the search sees it in the release profile. Wiping is a best effort,
//! and the search for old bytes of the stack sees only the first steps of a call. The signer waits at each reply
//! while its reference string has forgotten the parties.
mod common;
#[path = "../../unaided/tests/painted/mod.rs"]
mod painted;

use std::hint::black_box;

use common::unaided::{keygen, lucky};
use harness::Meter;
use harness::seed::Seeds;
use moulin_block::suite::Ten;
use moulin_block::{BLOCKS, Block, Tables};
use moulin_unaided::engine::Plain;
use moulin_unaided::{Crs, Prepare};
use painted::{MOST, carry, longest, painted, seat};

#[test]
fn a_signer_frees_no_old_bytes() {
    let (mut crs, seeds) = (Crs::new(), Seeds::Fixed("leftover"));
    let key = lucky(|n| keygen::<Plain>(&mut Meter::new(2), &mut crs, (2, 2), BLOCKS, seeds, n)).unwrap();
    let mut forgot = Crs::new();
    for crs in [&mut crs, &mut forgot] {
        crs.prepare_batch(&key.committee, &key.key, &[1, 2], 8).unwrap();
    }
    forgot.forget_parties();
    let (tables, forgot, mut ready) = (Tables::new(crs), Tables::new(forgot), [None, None]);
    let (at, task) = Block::<Plain, Ten>::coordinator(&tables, &key.committee, &key.key, &[1, 2]).unwrap();
    let start = |i: usize| {
        Block::<Plain, Ten>::party(&tables, &key.identities[i], &key.shares[i], &task, [i as u8; 64])
    };
    carry(
        at,
        &tables,
        ready
            .iter_mut()
            .enumerate()
            .map(|(i, done)| seat(&tables, Some(&forgot), || start(i), done))
            .collect(),
    );
    assert_eq!(longest().max(MOST), MOST, "a block");
    painted(|| drop(black_box(Box::new(ready))));
    assert_eq!(longest().max(MOST), MOST, "the end of the block");
}
