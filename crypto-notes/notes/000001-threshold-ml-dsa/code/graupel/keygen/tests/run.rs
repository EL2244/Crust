//! Whole key generations of honest parties against known answers. WRITE_VECTORS=1 writes the files anew.
mod common;
#[path = "../../core/tests/common/mod.rs"]
mod signing;
#[path = "common/whole.rs"]
mod whole;

use graupel::dealer::Dealt;
use graupel::engine::Fhe;
use graupel::sharing::lagrange;
use graupel::table::Table;
use graupel_fhe::opening::{PRIMES, Ring};
use graupel_keygen::draws::places::OPENING;
use graupel_keygen::engine::{Lattice, Plain};
use graupel_keygen::upload::TRIAL_BOUND;
use harness::Meter;
use signing::memo::Memo;
use whole::{SEEDS, generate};

#[test]
fn a_key_from_the_lattice_engine_signs() {
    let head = "One key generation of 2 of 3. See README.md.";
    let key = generate::<Lattice>("lattice.txt", head, (2, 3), Some(TRIAL_BOUND));
    let table = Table::load_with(&key.table, |r| Fhe::load(&mut |row| r.row(row)).map(Memo::new)).unwrap();
    // An uploader signs with the party that did not upload, and three stock verifiers check each signature.
    signing::run(&mut Meter::new(3).with_threaded_parties(), &key, &table, &[1, 3], 1, SEEDS).unwrap();
}

/// Whether the shares of these parties give a key with values in -1, 0 and 1.
fn give_a_ternary_key(key: &Dealt, parties: &[u8]) -> bool {
    let shares = Vec::from_iter(parties.iter().map(|&p| key.shares[p as usize - 1].share().to_vec().into()));
    let sum = Ring::new().combine(&shares, &Vec::from_iter(parties.iter().map(|&p| lagrange(parties, 0, p))));
    sum[..OPENING].iter().all(|&x| x <= 1 || x as u64 == PRIMES[0] - 1)
}

#[test]
fn shares_from_the_plain_engine_have_the_committees_degree() {
    let key = whole::on_the_plain_engine();
    assert!(give_a_ternary_key(&key, &[1, 2, 4]) && give_a_ternary_key(&key, &[2, 3, 4]));
    assert!(!give_a_ternary_key(&key, &[1, 4]));
    let mut meter = Meter::new(2).with_threaded_parties();
    let key = common::run_part::<Plain>(&mut meter, 0..usize::MAX, (2, 2), SEEDS, None, &mut |_, _, _| ());
    assert!(give_a_ternary_key(&key.unwrap().unwrap(), &[1, 2]));
}
