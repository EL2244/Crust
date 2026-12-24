//! Deals a key of 2 of 3, moves it to a new committee of 3 of 4, and lets the new committee sign its key file and a
//! message on the homomorphic engine. The public key stays, and stock verifiers accept the signature.
#[path = "../../core/tests/common/mod.rs"]
mod common;
#[path = "../tests/common/mod.rs"]
mod resharing;

use common::memo::Memo;
use graupel::dealer::{Dealt, deal};
use graupel::engine::Fhe;
use graupel::ext::key_file_holds;
use graupel::party::Approval;
use graupel::table::Table;
use graupel_reshare::{Committee, kem_public_key};
use harness::Meter;
use harness::seed::{Seeds, fresh};

fn main() {
    // Each place of each committee has an ML-KEM seed of its own.
    let hosts: Vec<[u8; 64]> = (0..7).map(|_| fresh()).collect();
    let old = Committee { threshold: 2, order: 0, keys: hosts[..3].iter().map(kem_public_key).collect() };
    let new = Committee { threshold: 3, order: 1, keys: hosts[3..].iter().map(kem_public_key).collect() };
    let mut dealt = deal(2, 3, &fresh());
    old.register(&mut dealt).expect("the keys are fit");
    let table = Table::load_with(&dealt.table, |reader| Fhe::load(&mut |row| reader.row(row)).map(Memo::new))
        .expect("the dealer's table loads");
    let (shares, group) =
        resharing::run(&mut Meter::new(7), &dealt, &table, &hosts, &[1, 3], &new, Seeds::Fresh, 0).unwrap();
    println!("the key moved from 2 of 3 to 3 of 4, and each new share has its mark");

    let (moved, signers) = (Dealt { group, shares, table: Vec::new() }, [1u8, 2, 4]);
    let (report, mut meter, mut signature) = (moved.shares[0].report(), Meter::new(4), None);
    while signature.is_none() {
        let mut prepared = common::prepare(&mut meter, &moved, &table, &signers, 1, Seeds::Fresh, 0).unwrap();
        for attempt in 0..7u8 {
            let request = |batch: graupel::coordinator::Batch| batch.request_key_file(&[attempt], &report);
            let approve = |i: usize, _: &_| Approval::key_file(&moved.shares[i], &signers);
            (prepared, signature) =
                common::session_on(&mut meter, &table, &signers, prepared, request, &approve).unwrap();
            if signature.is_some() {
                break;
            }
        }
    }
    let file = [report, signature.unwrap()].concat();
    assert!(key_file_holds(&dealt.group.public_key, &dealt.group.table, &file));
    println!("the key file of {} bytes holds, so the old hosts may erase their shares", file.len());
    common::run(&mut meter, &moved, &table, &signers, 1, Seeds::Fresh).unwrap();
    println!("stock verifiers accept a signature of the new committee under the old public key");
}
