//! Small runs for the check on secrets (ct.sh), beside a late party, liars and a part that does not come.
#[path = "../tests/common/mod.rs"]
mod common;
use common::*;
use harness::seed::Seeds;
use varve::ext::CAPSULE;
use varve::hash::DIGEST;
use varve::{Done, Row, Step, Table, certified, count::COMPLAINT, lab, named, padded, unpadded};

/// Stores the table, reads it again, and opens the seed of a view from padded fields.
fn vote(world: &World, done: Done, view: u64, voters: [u16; 5]) {
    let (setup, root) = (&world.setup, done.table.root());
    assert!(certified(setup, &root, &done.proof));
    let table = Table::from_bytes(setup, &root, &done.table.to_bytes()).unwrap();
    let (head, u) = (&table.head, table.place_of(setup, view).unwrap() + 1);
    let row = Row::from_path(setup, &root, head, u, &table.rows[u - 1].to_bytes(), &table.path(u)).unwrap();
    let field =
        |j| unpadded(setup, head, j, &padded(setup, &field_of(world, &table, j, u).unwrap())).unwrap();
    let fields = voters.map(field);
    assert!(row.check(setup, head, view, voters[0], &fields[0]).is_some());
    let seed = row.open_seed(setup, head, view, &voters, &fields).unwrap().0;
    world.of(voters[0]).sign(b"vote", &seed, &world.seeds.get("vote", 0, view)).unwrap();
    assert_eq!(named(setup, &[seed; 5]), Some(seed));
}

fn main() {
    let world = World::new(7, SMALL, Seeds::Fixed("ct"));
    let at = |draft: &Draft, step: Step| draft.step == step as u8;

    // Party 7 is late. Party 2 complains falsely, spoils its capsule to 7 and lies in each opening.
    let mut liar = With::change(|d| {
        if d.sender != 2 {
            return false;
        }
        if at(d, Step::State) {
            d.body[0] = COMPLAINT;
        } else if at(d, Step::File) {
            d.body[5] ^= 1;
        } else if at(d, Step::Coin) || at(d, Step::Spread) || at(d, Step::Gather) {
            bump(&mut d.body, 0);
            d.parts.iter_mut().filter(|part| !part.is_empty()).for_each(|part| bump(part, 0));
        }
        true
    });
    let done = run(&world, &[7], &mut liar).swap_remove(0).unwrap();
    assert_eq!(field_of(&world, &done.table, 7, 2).unwrap()[0], 0b1101);
    let stranger = lab::voter(world.of(6), 7, &done.table.head, &done.table.capsules).unwrap();
    assert!(stranger.field(&world.setup, &done.table.head, &done.table.rows[1], 2).is_none());
    vote(&world, done, 2, [1, 3, 4, 5, 7]);

    // Dealer 1 gives 2 a false capsule and 7 a false point, and does not count. Party 2 spoils its file for 1.
    // The part of dealer 7 does not reach 6, which erases its points.
    let mut liars = With::change(|d| {
        if d.sender == 1 && at(d, Step::Deal) {
            redeal(&world, &all_but(7, &[]), d, |parts| {
                parts[1][7] ^= 1;
                bump(&mut parts[6][CAPSULE..], 0);
            });
        } else if d.sender == 2 && at(d, Step::File) {
            bump(&mut d.body[CAPSULE..], 0);
        }
        d.sender <= 2
    });
    liars.show = Box::new(|_, reader, replies| {
        let mut other = replies.to_vec();
        (reader == 6 && other[6][4] == Step::Deal as u8).then(|| {
            let end = other[6].len() - Draft::of(7, [0; DIGEST], &other[6]).parts[6].len() - 9;
            other[6][end] ^= 1;
            other
        })
    });
    let mut done = run(&world, &[], &mut liars);
    assert!(done[5].take().unwrap().carry.unwrap().tails().is_empty());
    let done = done.swap_remove(2).unwrap();
    assert!(done.table.head.missing == [1] && field_of(&world, &done.table, 1, 1).unwrap()[0] == 0b1101);
    vote(&world, done, 4, [1, 3, 4, 6, 7]);
}
