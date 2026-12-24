//! Majority Moulin: one plain batch under the sealed layer. Arguments: T, N, the parties of the batch (T) and the
//! attempts (32).
#![allow(clippy::result_large_err)]
extern crate party_heap as harness;
#[path = "../../../moulin/majority/support/run.rs"]
mod run;

use harness::heap::{self, Owner, mb};
use harness::seed::Seeds;
use harness::{Meter, core_tables, number, stock};
use moulin_majority::committee::Task;

fn main() {
    let (t, n) = (number(1, 3), number(2, 5));
    let (size, attempts, roots) = (number(3, t), number(4, 32), core_tables());
    let (mut world, mut meter) = (run::World::new(n, Seeds::Run(0)), Meter::new(n));
    let committee = world.committee(t, 0, n);
    let shared = world.keygen(&mut meter, &committee, 0).ok().unwrap();
    let task = Task::batch(&shared, &Vec::from_iter(1..=size as u8), attempts, 0, 0).unwrap();
    heap::start();
    let mut batch = world.prepare(&mut meter, &shared, 0, task.clone()).ok().unwrap();
    let dealers = 2 * committee.f() + 1;
    println!("{t} of {n}, a plain batch of {attempts} on {size} parties");
    println!("  fullest of the first 2f + 1 = {dealers}: {}", heap::fullest(0..dealers));
    if size > dealers {
        println!("  fullest of the others: {}", heap::fullest(dealers..size));
    }
    println!("  tables of roots: {:.1} MB", mb(roots));
    println!("  coordinator: {}", heap::of(Owner::Coordinator));
    let (left, message) = (batch.left(), run::framed(b"", b"m"));
    let one = |a| world.sign(&mut meter, &mut batch, 0, &task, &[a], &message).ok().unwrap().pop();
    let signature = left.into_iter().filter_map(one).next().expect("an attempt signs");
    stock::assert_verifies(shared.key.bytes(), b"", b"m", &signature);
}
