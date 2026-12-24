//! Unaided Moulin: one batch on the lattice engine under FIPS 204's key. Arguments: T, N and the attempts (32).
extern crate party_heap as harness;
#[path = "../../../moulin/unaided/tests/common/mod.rs"]
mod common;

use common::{STANDARD, batch_on, key, last_signers, lucky, numbers, sign, string};
use harness::heap::{self, Owner, mb};
use harness::seed::Seeds;
use harness::{Meter, core_tables, number, stock};
use moulin_unaided::engine::Lattice;

fn main() {
    let (t, n, attempts, seeds) = (number(1, 2), number(2, 3), number(3, 32) as u8, Seeds::Run(0));
    let (mut meter, roots) = (Meter::new(n), core_tables());
    let group = key::<Lattice>(&mut meter, (t, n), STANDARD, seeds).unwrap();
    let signers = last_signers(&group);
    let crs =
        heap::call(Owner::Tables, 0, || string(&group.committee, &group.key, &signers, attempts)).unwrap();
    heap::start();
    let mut ready =
        lucky(|k| batch_on::<Lattice>(&mut meter, &crs, &group, &signers, attempts, seeds, k)).unwrap();
    let (party, tables) = (heap::fullest(numbers(&group, &signers)), heap::of(Owner::Tables).now);
    println!("{t} of {n}, a batch of {attempts}");
    println!("  fullest signer: {party}");
    println!("  reference string: {:.1} MB; tables of roots: {:.1} MB", mb(tables - roots), mb(roots));
    println!("  peak with both: {:.1} MB", mb(tables + party.peak));
    println!("  coordinator: {}", heap::of(Owner::Coordinator));
    let left = ready.coordinator.left();
    let one = |a| sign(&mut meter, &mut ready, &[a], b"m").unwrap().pop();
    let signature = left.into_iter().filter_map(one).next().expect("an attempt signs");
    stock::assert_verifies(group.key.public_key(), b"", b"m", &signature);
}
