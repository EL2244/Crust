//! Differences that cancel, in the check of a field of Varve (crate varve) with N = 4 and T = 3.
//! A short key fits if its tag equals the entry of the table in all 21 values (CheckField in specs/varve.md). The loop
//! equal joins their differences by "or". In the variant it joins them by "xor", so one key in about 4,096 fits.
//! The forger is no party and reads the certified table alone. It tries 65,536 keys for each of three parties.
//! The judge opens the seed of a view on the forged fields, and compares it with the seed from the true votes.
#[path = "../../../varve/tests/common/mod.rs"]
mod common;
use attacks_general::report;
use common::{Calm, field_of, run, small};

#[test]
fn false_fields_open_another_seed() {
    let world = small(4);
    let table = run(&world, &[], &mut Calm).swap_remove(0).unwrap().table;
    let (setup, head, row, voters) = (&world.setup, &table.head, &table.rows[0], [1, 2, 3]);
    let key = |k: u32| [&k.to_le_bytes()[..], &[0; 28]].concat();
    let fits = |j: u16| (0..1 << 16).find(|&k| row.check(setup, head, 1, j, &key(k)).is_some());
    let found: Vec<u32> = voters.into_iter().filter_map(fits).collect();
    let forged = row.open_seed(setup, head, 1, &voters, &found.iter().map(|&k| key(k)).collect::<Vec<_>>());
    let votes = voters.map(|j| field_of(&world, &table, j, 1).unwrap());
    let seed = row.open_seed(setup, head, 1, &voters, &votes).unwrap().0;
    let tries = found.iter().map(|k| k + 1).sum::<u32>() + ((3 - found.len() as u32) << 16);
    let figures = format!("{} of 3 fields fit after {tries} keys", found.len());
    report("Varve, forged fields", forged.is_some_and(|other| other.0 != seed), false, &figures);
}
