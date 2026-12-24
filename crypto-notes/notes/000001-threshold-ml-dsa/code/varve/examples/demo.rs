//! Seven parties prepare seeds. One is late and one deals a false point, and every quorum opens the same seed.
#[path = "../tests/common/mod.rs"]
mod common;
use common::*;
use harness::seed::{Seeds, fresh};
use harness::{Meter, Phase, hex, stock};
use varve::{Plan, Step, Table, certified, named};

fn main() {
    let plan = Plan { views: 64, spare: 960, first: 1, every: 1, count: 0, timely: false };
    let world = World::new(7, plan, Seeds::Fresh);
    let (setup, mut meter) = (&world.setup, Meter::new(7));
    // Party 2 gives party 6 a false point.
    let mut faults = With::edit(&[2], Step::Deal, |draft| {
        redeal(&world, &[1, 2, 3, 4, 5, 6], draft, |parts| bump(&mut parts[5][varve::ext::CAPSULE..], 0))
    });
    let done = session(&mut meter, &world, &[7], &mut faults).swap_remove(0).unwrap();
    let (root, rounds) = (done.table.root(), meter.of(Phase::Offline).rounds);
    println!("The session took {rounds} rounds. Dealers {:?} count.", done.table.head.dealers);

    // The late party fetches the table under its certified root, and the join list that gives its run.
    assert!(certified(setup, &root, &done.proof));
    let table = Table::from_bytes(setup, &root, &done.table.to_bytes()).unwrap();
    let head = &table.head;
    for view in [1, 64, 1_000_000] {
        let row = &table.rows[table.place_of(setup, view).unwrap()];
        let subject = [b"notarize".as_slice(), &view.to_le_bytes()].concat();
        // Each vote is a stock signature, and its field travels beside it.
        let mut fields = Vec::new();
        for j in 1..=7 {
            let vote = world.of(j).sign(b"vote", &subject, &fresh()).unwrap();
            stock::assert_verifies(&world.listings[j as usize - 1].verifying, b"vote", &subject, &vote);
            let voter = world.voter(j, &table).unwrap();
            fields.push(voter.field(setup, head, row, view).unwrap());
        }
        let mut seeds = Vec::new();
        for left_out in 0..49 {
            let (a, b) = (left_out / 7 + 1, left_out % 7 + 1);
            let voters: Vec<u16> = (1..=7).filter(|&j| j != a && j != b).collect();
            if a < b {
                let chosen: Vec<_> = voters.iter().map(|&j| fields[j as usize - 1].clone()).collect();
                seeds.push(row.open_seed(setup, head, view, &voters, &chosen).unwrap().0);
            }
        }
        assert!(seeds.iter().all(|s| *s == seeds[0]));
        println!("View {view}: all {} quorums open the seed {}.", seeds.len(), hex(&seeds[0]));

        // A finalize vote signs the seed, so a finalization shows it with no table.
        let claims = [seeds[0], [9; 32], seeds[0], [9; 32], seeds[0], seeds[0], seeds[0]];
        for (j, claim) in (1..).zip(&claims) {
            let message = [b"finalize".as_slice(), &view.to_le_bytes(), claim].concat();
            let vote = world.of(j).sign(b"vote", &message, &fresh()).unwrap();
            stock::assert_verifies(&world.listings[j as usize - 1].verifying, b"vote", &message, &vote);
        }
        assert_eq!(named(setup, &claims), Some(seeds[0]));
    }
    println!("Stock verifiers accept all votes, and five of seven finalize votes name the same seed.");
}
