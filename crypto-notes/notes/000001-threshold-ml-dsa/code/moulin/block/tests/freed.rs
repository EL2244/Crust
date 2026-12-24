//! A signer frees no block of the heap that holds bytes of its own alone.
mod common;
#[path = "../../unaided/tests/sought/mod.rs"]
mod sought;

use common::unaided::{keygen, lucky};
use harness::Meter;
use harness::seed::Seeds;
use moulin_block::suite::Ten;
use moulin_block::{BLOCKS, Block, Tables};
use moulin_unaided::Crs;
use moulin_unaided::engine::Plain;
use sought::{carry, each_stop, seat};

#[test]
fn a_signer_frees_no_secret() {
    let (mut crs, seeds) = (Crs::new(), Seeds::Fixed("freed"));
    let key = lucky(|n| keygen::<Plain>(&mut Meter::new(3), &mut crs, (2, 3), BLOCKS, seeds, n)).unwrap();
    let mut tables = Tables::new(crs);
    tables.prepare(&key.committee, &key.key, &[1, 2, 3]).unwrap();
    each_stop(1, 5, |run, rounds| {
        let (at, task) =
            Block::<Plain, Ten>::coordinator(&tables, &key.committee, &key.key, &[1, 2, 3]).unwrap();
        let start = |i: usize| {
            Block::<Plain, Ten>::party(&tables, &key.identities[i], &key.shares[i], &task, [7 + i as u8; 64])
        };
        let seats = (0..3).map(|i| seat(&tables, run.at(Some(i), || start(i))));
        carry(run, at, &tables, seats.collect(), rounds)
    });
}
