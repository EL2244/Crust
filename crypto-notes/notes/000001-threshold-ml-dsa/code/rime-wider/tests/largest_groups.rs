//! The largest row of group estimates, on a dealt key that six parties load with the whole key check.
use harness::meter::thread_time;
use harness::seed::Seeds;
use harness::{Meter, stock};
use rime_wider::{Group, Row, Signer};

#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

/// The first six parties load side by side, and 20 messages are signed by sets of T among them, in turn.
fn six_load_and_sign(t: u16, n: u16) {
    let (row, seeds) = (Row::find_form(2, t, n, 0, false).unwrap(), Seeds::Run(0));
    let own: Vec<[u8; 64]> = (0..row.parties()).map(|i| seeds.get("party", i, 0)).collect();
    let keys: Vec<Vec<u8>> = own.iter().map(rime_wider::enrol).collect();
    let (record, parcels) = rime_wider::deal(&row, &keys, &seeds.get("dealer", 0, 0)).unwrap();
    let load = |i: usize| {
        let (party, seconds) =
            thread_time(|| Signer::load(&row, &own[i], i as u16 + 1, &record, &keys, &parcels[i]));
        let party = party.unwrap();
        println!("party {} loads in {seconds:.0} s and keeps {} bytes", i + 1, party.stored());
        party
    };
    let parties: Vec<Signer> = std::thread::scope(|s| {
        let start =
            |i| std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, move || load(i)).unwrap();
        let threads: Vec<_> = (0..6).map(start).collect();
        threads.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let (g, mut meter, mut number) = (Group::read(&record).unwrap(), Meter::new(row.parties()), 0);
    for k in 0..20 {
        let s = (0..row.signers()).map(|a| 1u64 << ((k + a) % 6)).sum();
        let message = format!("message {k}").into_bytes();
        let mut sessions = (0..40).map(|_| {
            number += 1;
            demo::session(&mut meter, &g, &parties, s, &message, |i| seeds.get("fresh", i, number)).unwrap()
        });
        stock::assert_verifies(g.public_key(), b"", &message, &sessions.find_map(|x| x).unwrap());
    }
}

#[test]
fn three_of_ten() {
    six_load_and_sign(3, 10);
}

/// cargo test --release -p rime-wider --test largest_groups -- --ignored --nocapture
#[test]
#[ignore = "about two hours on six cores and 11 GB, in the release profile"]
fn five_of_twenty_five() {
    six_load_and_sign(5, 25);
}
