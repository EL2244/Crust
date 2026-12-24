//! Unaided Moulin on one large block of 238 attempts. Arguments: T (up to 40) and N.
extern crate party_heap as harness;
#[path = "../../../moulin/block/tests/common/mod.rs"]
mod common;

use common::unaided::{key, last_signers, lucky, numbers, sign};
use common::{block, tables};
use harness::heap::{self, Owner, mb};
use harness::seed::Seeds;
use harness::{Meter, core_tables, number, stock};
use moulin_block::{BLOCKS, Eighteen};
use moulin_unaided::engine::{Lattice, long};

fn main() {
    let (t, n, seeds) = (number(1, 2), number(2, 3), Seeds::Run(0));
    let (mut meter, roots) = (Meter::new(n), core_tables());
    let group = key::<Lattice>(&mut meter, (t, n), BLOCKS, seeds).unwrap();
    let signers = last_signers(&group);
    let made =
        heap::call(Owner::Tables, 0, || tables::<Eighteen>(&group.committee, &group.key, &signers)).unwrap();
    heap::start();
    let mut ready =
        lucky(|k| block::<long::Lattice, _>(&mut meter, &made, &group, &signers, seeds, k)).unwrap();
    println!("{t} of {n}, a block with {} live attempts", ready.coordinator.left().len());
    let (party, tables) = (heap::fullest(numbers(&group, &signers)), heap::of(Owner::Tables).now);
    println!("  fullest signer: {party}");
    println!("  the ready block, as the end less what was held before: {} bytes", party.now - party.before);
    println!("  tables of the block: {:.1} MB; tables of roots: {:.1} MB", mb(tables - roots), mb(roots));
    let left = ready.coordinator.left();
    let one = |a| sign(&mut meter, &mut ready, &[a], b"m").unwrap().pop();
    let signature = left.into_iter().filter_map(one).next().expect("an attempt signs");
    stock::assert_verifies(group.key.public_key(), b"", b"m", &signature);
}
