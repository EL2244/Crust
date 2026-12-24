//! Parties make a key and sign, and stock verifiers accept. Then all processes start again and sign, until a response
//! waits for its credit. The argument names a row. Rows below 32 run the whole key check, where they have one, and
//! rows from 64 on a short one. Both make a file for the key. Rows from 96 on take the matrix of a stored file, but
//! for 211 to 216. The default is 97, for nine signers.
#[path = "../tests/common/mod.rs"]
mod common;

use common::Keys;
use common::world::World;
use harness::seed::Seeds;
use harness::{Meter, stock};

fn main() {
    let named = std::env::args().nth(1).map_or(Some(97), |a| a.parse().ok());
    let Some(row) = named.and_then(rime_earned::Row::find) else {
        let all: Vec<u8> = (0..=255).filter(|&r| rime_earned::Row::find(r).is_some()).collect();
        eprintln!("The argument names no row. The rows are {all:?}.");
        std::process::exit(2)
    };
    let number = row.number();
    if number >= 32 {
        println!("Row {number} is a row for tests, which the theorem does not cover.");
    }
    // All seeds follow from one fresh value, since a party takes up its key from its seed.
    let seeds = Seeds::Fixed(harness::hex(&harness::seed::fresh::<32>()).leak());
    let (t, n, cores) = (row.threshold(), row.parties(), common::cores());
    let keys = Keys::with_no_dealer(&mut Meter::new(n).with_threaded_parties(), number, seeds, cores as u64)
        .expect("a key");
    let mut w = World::new(&keys, &keys.file(cores), seeds, 3);
    let rate =
        w.coordinator.file().rate(w.coordinator.group(), &harness::seed::fresh()).expect("a file of the key");
    println!("The file passes its test: {}.", rate.passes());
    let set = w.last_set();
    let sig = w.sign(&mut Meter::new(n), set, b"", b"a message").expect("a signature");
    stock::assert_verifies(w.coordinator.group().public_key(), b"", b"a message", &sig);
    println!("{t} of {n} signed in {} sessions, and stock verifiers accept {} bytes.", w.used, sig.len());

    let (mut restarts, used, waits) = (0, w.used, w.waits);
    w.spare = 0;
    while w.waits == waits {
        assert!(restarts < 64, "a response waits after some restart");
        w.crash(set);
        restarts += 1;
        w.sign(&mut Meter::new(n), set, b"", b"again").expect("a signature");
    }
    println!(
        "After restart {restarts} a response waited for {} more sessions of {} attempts at the price {}, and then \
         left. Sessions used since the first restart: {}.",
        w.coordinator.refill(),
        row.attempts(),
        row.price(),
        w.used - used
    );
}
