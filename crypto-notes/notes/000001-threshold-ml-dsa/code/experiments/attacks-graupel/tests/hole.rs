//! A record with zeros over five of the six primes of its share, 268,800 bytes that end with the share. The duty that is dropped: a host loads by unseal,
//! which tests the checksum. The call decode takes the record, and each share of v is then an exact equation modulo
//! the first prime. calc/security/attacks-graupel-record.py solves such equations on smaller rings.
#[path = "../../../graupel/core/tests/common/mod.rs"]
mod common;

use attacks_graupel::report;
use common::clear::{self, Clear};
use graupel::dealer::{Dealt, deal_with};
use graupel::engine::{Engine, ciphertext_hash, public_vectors};
use graupel::fips::PublicKey;
use graupel::hash::{self, label};
use graupel::key::{GroupKey, KeyShare};
use graupel::pick::{Offsets, autocorrelation, pick};
use graupel::session::{Prepared, Task, V_SHARE, formatted};
use graupel::sharing::{SHARE_BYTES, Weighted};
use graupel::table::Table;
use graupel::{coordinator, party, wire};
use graupel_fhe::opening::PRIMES;
use harness::seed::fixed;

/// One batch and two online rounds of party 1, on this record, beside the corrupt party 2. Gives how many of the values
/// that the coordinator reads are the true product of the ciphertext's second half and the weighted share.
fn exact(dealt: &Dealt, table: &Table<Clear>, record: &KeyShare) -> String {
    let (shares, signers, all) = ([record, &dealt.shares[1]], [1, 2], [0, 1, 2, 3, 4, 5, 6]);
    let (started, task) = coordinator::start(&dealt.group, 1, &signers).unwrap();
    let start = |i: usize| party::start(shares[i], table, &task, &fixed("fresh", i as u64)).unwrap();
    let (states, sent): (Vec<_>, Vec<_>) = (0..2).map(start).unzip();
    let (listed, commitments) = started.list_commitments(&sent).unwrap();
    let (states, sent): (Vec<_>, Vec<_>) =
        states.into_iter().map(|s| s.open_coin(&commitments).unwrap()).unzip();
    let (listed, coins) = listed.list_openers(&sent).unwrap();
    let (states, sent): (Vec<_>, Vec<_>) =
        states.into_iter().map(|s| s.commit_nonces(table, &coins).unwrap()).unzip();
    let (batch, bodies) = listed.collect(&sent).unwrap();
    let (requested, request) = batch.request(&all, b"", b"m").unwrap();
    let open = |s: party::NoncesCommitted<Clear>| {
        let batch = s.finish(&bodies).unwrap();
        let approval = common::approve(&batch, b"", b"m");
        batch.open_w(&request, &approval).unwrap()
    };
    let (mut states, sent): (Vec<_>, Vec<_>) = states.into_iter().map(open).unzip();
    let openers = requested.list_openers(&sent).unwrap().1;
    let message = states.swap_remove(0).share_statistic(table, &openers).unwrap().1;

    let (ring, engine, id) = (table.ring(), table.engine(), request.first_chunk::<64>().unwrap());
    let (task, pk) = (Task::decode(&dealt.group, &task).unwrap(), PublicKey::decode(&dealt.group.public_key));
    let mu = pk.mu(&formatted(b"", b"m").unwrap());
    let coin = task.coin(&commitments, &coins).unwrap();
    let mut block = engine.evaluate(&public_vectors(&hash::block_id(&coin, 0)));
    let view = hash::opening_view(&hash::view_bodies(id, &signers, &bodies), &all, &mu);
    let view = hash::view_openers(&view, &all, &signers, &openers);
    let (p, weighted) = (u128::from(PRIMES[0]), Weighted::new(ring, dealt.shares[0].share(), &signers, 1));
    let cofactor = PRIMES[1..].iter().fold(1, |x, &q| x * u128::from(q) % p);
    let right = (0..7).filter(|&k| {
        let w = Prepared::read(&task, &bodies, k).unwrap().open_w(&task, id, &openers, 7, k).unwrap();
        let c = pick(&Offsets::new(&pk), &mu, &w).unwrap().c;
        let ct = engine.statistic(&engine.attempt(&mut block, k), &c, &autocorrelation(&c));
        let key = &dealt.shares[1].pair_keys()[..32];
        let pad =
            hash::pad(key, label::PAD_V, 1, 2, &view, k, Some(&ciphertext_hash(ring, &ct)), 1, V_SHARE)[0];
        let first = (((ring.fractions(&ct.c0, 1)[0] >> 64) * u128::from(V_SHARE)) >> 64) as u64;
        let sent = wire::read(&message[6 * k..6 * k + 6], 1, V_SHARE).unwrap()[0];
        let left = u128::from((sent + 2 * V_SHARE - pad - first) % V_SHARE);
        let read = (2 * left * p + u128::from(V_SHARE)) / (2 * u128::from(V_SHARE)) * cofactor % p;
        read == u128::from(ring.residues(&ring.mul(&ct.c1, weighted.slots()), 1)[0])
    });
    format!("{} of 7", right.count())
}

#[test]
fn a_hole_over_five_primes() {
    let dealt = deal_with(2, 3, &fixed("hole", 0), &mut |s, table| table.extend_from_slice(&clear::part(s)));
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    let holed = |primes: usize| {
        let (mut bytes, end) = (dealt.shares[0].sealed().to_vec(), GroupKey::BYTES + 1 + SHARE_BYTES);
        bytes[end - primes * SHARE_BYTES / 6..end].fill(0);
        bytes
    };
    report("unseal takes the record with the hole", KeyShare::unseal(&holed(5)).is_ok(), "false");
    for (primes, expected) in [(0, "0 of 7"), (4, "0 of 7"), (5, "7 of 7")] {
        let bytes = holed(primes);
        let record = KeyShare::decode(&bytes[..bytes.len() - 32]).unwrap();
        report(
            &format!("exact equations by decode, zeros at {primes} primes"),
            exact(&dealt, &table, &record),
            expected,
        );
    }
}
