//! At a signer the block of the heap that holds the state of a session holds zeros alone when it is freed: after any
//! round, at an abort and at the end.
#[path = "../../unaided/tests/blocks/mod.rs"]
mod blocks;
mod common;

use blocks::{carry, each_stop, seat};
use common::unaided::{keygen, lucky};
use harness::Meter;
use harness::seed::Seeds;
use moulin_block::suite::Ten;
use moulin_block::{BLOCKS, Block, Tables};
use moulin_unaided::Crs;
use moulin_unaided::engine::Plain;

#[test]
fn a_block_overwrites_its_state() {
    let (mut crs, seeds) = (Crs::new(), Seeds::Fixed("places"));
    let key = lucky(|n| keygen::<Plain>(&mut Meter::new(2), &mut crs, (2, 2), BLOCKS, seeds, n)).unwrap();
    let mut tables = Tables::new(crs);
    tables.prepare(&key.committee, &key.key, &[1, 2]).unwrap();
    let rounds = each_stop::<Block<Plain, Ten>, ()>(2, |rounds| {
        let (at, task) =
            Block::<Plain, Ten>::coordinator(&tables, &key.committee, &key.key, &[1, 2]).unwrap();
        let start = |i: usize| {
            Block::<Plain, Ten>::party(&tables, &key.identities[i], &key.shares[i], &task, [i as u8; 64])
        };
        carry(at, &tables, Vec::from_iter((0..2).map(|i| seat(&tables, start(i)))), rounds)
    });
    assert!(rounds > 10);
}
