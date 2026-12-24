//! One run for the check of secrets (code/ct.sh) on the engine in the clear. The dealer and its table are public here
//! (ct-dealer.rs checks the dealer), so that the check sees the parties alone: each key share is marked secret byte by
//! byte, and the harness marks the parties' fresh seeds secret and opens each message that a party sends.
#[path = "../tests/common/mod.rs"]
mod common;

use common::clear::{self, Clear};
use graupel::coordinator;
use graupel::dealer::deal_with;
use graupel::key::{GroupKey, KeyShare};
use graupel::party::{Approval, Batch};
use graupel::table::Table;
use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let mut dealt =
        deal_with(2, 3, &[7; 64], &mut |secrets, table| table.extend_from_slice(&clear::part(secrets)));
    // A share's bytes are the public group key and the party's number, then its secrets (the share of the opening key,
    // the pair keys and the coin key), and then 137 public bytes on its committee.
    let secret_from = GroupKey::BYTES + 1;
    for share in dealt.shares.iter_mut() {
        let mut bytes = share.encode();
        let secret_to = bytes.len() - 137;
        for byte in bytes[secret_from..secret_to].iter_mut() {
            *byte = ct::secret(*byte);
        }
        *share = KeyShare::unseal(&graupel::stored::seal(&bytes)).expect("a share decodes");
        let mark = graupel::mark::to_store(share).expect("a dealer marks");
        graupel::mark::restore(share, &mark).expect("the mark holds");
    }
    let table = Table::load_with(&dealt.table, Clear::load).expect("the table loads");
    let signatures =
        common::run(&mut Meter::new(3), &dealt, &table, &[1, 2], 1, Seeds::Fixed("graupel/ct")).unwrap();
    println!("{} signature, checked by the stock verifiers", signatures.len());

    // One session on the key file, and then a session that each signer gives up after its first message.
    let (mut meter, signers, report) = (Meter::new(3), [1, 2], dealt.shares[0].report());
    let prepared =
        common::prepare(&mut meter, &dealt, &table, &signers, 1, Seeds::Fixed("graupel/ct key file"), 0)
            .unwrap();
    let request = |batch: coordinator::Batch| batch.request_key_file(&[0], &report);
    let approve = |i: usize, _: &Batch<Clear>| Approval::key_file(&dealt.shares[i], &signers);
    let (prepared, _) =
        common::session_on(&mut meter, &table, &signers, prepared, request, &approve).unwrap();
    let request = prepared.coordinator.request(&[1], b"", b"given up").unwrap().1;
    for batch in prepared.parties {
        let approval = common::approve(&batch, b"", b"given up");
        let opened = batch.open_w(&request, &approval).map_err(|refused| refused.abort).unwrap().0;
        assert!(!opened.abandon().spent());
    }
    println!("a session on the key file, and one given up");
}
