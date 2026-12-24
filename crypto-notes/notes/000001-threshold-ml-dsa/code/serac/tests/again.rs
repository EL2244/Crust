//! Batches that are played to the coordinator again.
#![cfg(feature = "lab")]
mod common;

use common::World;
use common::hand::until;
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::keys::Long;
use serac::coordinator::Want;
use serac::profile::Profile;
use serac::{Abort, Party, rule};

/// The salts and the request of a batch, the messages of each round, and the answers to Verdict.
type Record = (Vec<Vec<u8>>, Vec<u8>, Vec<Vec<Vec<u8>>>, Vec<Vec<u8>>);

fn record(w: &mut World, want: Want) -> Record {
    let (salts, mut rounds) = (w.salts(&mut Meter::new(w.terms.n), want).unwrap(), Vec::new());
    let request = w.coordinator.request(want, 1, &salts).unwrap();
    let mut sent: Vec<_> = w.parties.iter_mut().map(|p| p.join(&[8; 48], &request).unwrap()).collect();
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        rounds.push(sent);
        let step = |(p, b): (&mut Party, &Vec<u8>)| if last { p.verdict(b) } else { p.step(b) }.unwrap();
        sent = w.parties.iter_mut().zip(&replies).map(step).collect();
        if last {
            w.coordinator.passed(&sent).unwrap();
            return (salts, request, rounds, sent);
        }
    }
}

fn replay(w: &mut World, want: Want, (salts, request, rounds, ends): &Record) -> Result<(), Abort> {
    w.coordinator.ask();
    assert_eq!(w.coordinator.request(want, 1, salts).unwrap(), *request);
    rounds.iter().try_for_each(|sent| w.coordinator.batch(sent).map(drop))?;
    w.coordinator.passed(ends)
}

/// The attempt has spent its blocks and its nonce, so it alone bears the name. The twin runs after a close.
#[test]
fn a_batch_does_not_pass_again_while_its_attempt_is_in_flight() {
    for ((t, n, f), flies) in [(2, 3, 1), (3, 4, 1)].into_iter().flat_map(|c| [(c, true), (c, false)]) {
        let mut w = World::dealt(&Profile::row(t, n, f, 2).unwrap(), Long::Aes, Seeds::Fixed("flies"));
        w.parties.iter_mut().for_each(|p| p.leave_out(rule::CLOSE));
        w.coordinator.leave_out(rule::CLOSE);
        w.batch(&mut Meter::new(n), Want::Kits, 8).unwrap();
        let (nonces, attempts) = (record(&mut w, Want::Nonces), record(&mut w, Want::Attempts));
        until(&mut w, b"m", 3).unwrap();
        if !flies {
            w.coordinator.begin(b"", b"m").unwrap();
        }
        assert_eq!(replay(&mut w, Want::Nonces, &nonces), Ok(()));
        assert_eq!(replay(&mut w, Want::Attempts, &attempts).err(), flies.then_some(Abort::Used));
    }
}
