//! Deals a key for 2 of 3 parties, signs one message, and checks the signature with stock verifiers.
use graupel::coordinator;
use graupel::dealer::deal;
use graupel::engine::Fhe;
use graupel::key::GroupKey;
use graupel::party::{self, Approval, Batch};
use graupel::table::Table;
use harness::seed::fresh;
use harness::stock::assert_verifies;
use std::time::Instant;

/// The approval of the application: this message, under the key and with the signers that it chose.
fn approve(key: &GroupKey, signers: &[u8], message: &[u8]) -> Approval {
    Approval::message(&key.id(), signers, b"", message).expect("an empty context")
}

/// Preprocessing of one batch of one block by the two signers and the coordinator.
fn prepare(
    group: &GroupKey,
    shares: [&graupel::key::KeyShare; 2],
    table: &Table<Fhe>,
    signers: &[u8],
) -> (coordinator::Batch, [Batch<Fhe>; 2]) {
    let clock = Instant::now();
    let (started, task) = coordinator::start(group, 1, signers).unwrap();
    let [a, b] = shares.map(|share| party::start(share, table, &task, &fresh::<48>()).unwrap());
    let (listed, commitments) = started.list_commitments(&[a.1, b.1]).unwrap();
    let (a, b) = (a.0.open_coin(&commitments).unwrap(), b.0.open_coin(&commitments).unwrap());
    let (listed, openers) = listed.list_openers(&[a.1, b.1]).unwrap();
    let (a, b) = (a.0.commit_nonces(table, &openers).unwrap(), b.0.commit_nonces(table, &openers).unwrap());
    let (batch, reply) = listed.collect(&[a.1, b.1]).unwrap();
    println!("a batch of seven attempts, both signers in turn, in {:.1} s", clock.elapsed().as_secs_f64());
    (batch, [a.0.finish(&reply).unwrap(), b.0.finish(&reply).unwrap()])
}

fn main() {
    let clock = Instant::now();
    let dealt = deal(2, 3, &fresh());
    println!(
        "dealt a key and a table of {} bytes in {:.1} s",
        dealt.table.len(),
        clock.elapsed().as_secs_f64()
    );
    let clock = Instant::now();
    let table = Table::load(&dealt.table).expect("the dealer's table loads");
    println!("loaded the table in {:.1} s", clock.elapsed().as_secs_f64());
    let (signers, message) = ([1u8, 3], b"Two of three parties sign this message.");
    let shares = [&dealt.shares[0], &dealt.shares[2]];
    // About half of all attempts give a signature, so a batch rarely runs out; another batch then follows.
    loop {
        let (mut batch, [mut pa, mut pb]) = prepare(&dealt.group, shares, &table, &signers);
        for attempt in 0..7u8 {
            let clock = Instant::now();
            let approval = approve(&dealt.group, &signers, message);
            let (requested, request) = batch.request(&[attempt], b"", message).unwrap();
            let (a, b) = (pa.open_w(&request, &approval).unwrap(), pb.open_w(&request, &approval).unwrap());
            let (picked, openers) = requested.list_openers(&[a.1, b.1]).unwrap();
            let (a, b) = (
                a.0.share_statistic(&table, &openers).unwrap(),
                b.0.share_statistic(&table, &openers).unwrap(),
            );
            let (returned, v) = picked.return_v(&[a.1, b.1]).unwrap();
            let (a, b) = (a.0.respond(&table, &v).unwrap(), b.0.respond(&table, &v).unwrap());
            let (next, signatures) = returned.finish(&[a.1, b.1]).unwrap();
            (batch, pa, pb) = (next, a.0, b.0);
            println!(
                "attempt {attempt}: {} signature in {:.2} s",
                signatures.len(),
                clock.elapsed().as_secs_f64()
            );
            if let Some(signature) = signatures.first() {
                assert_verifies(&dealt.group.public_key, b"", message, signature);
                println!("ml-dsa, fips204 and aws-lc-rs accept the signature");
                return;
            }
        }
    }
}
