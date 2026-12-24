//! The key file: a signature on a report of the sharing, which a share signs only once it has the mark.
mod common;

use common::clear::{self, Clear};
use graupel::Abort;
use graupel::dealer::{Dealt, deal_with};
use graupel::ext::key_file_holds;
use graupel::fips::SET;
use graupel::key::KeyShare;
use graupel::party::Approval;
use graupel::session::key_file_form;
use graupel::stored;
use graupel::table::Table;
use harness::meter::Meter;
use harness::seed::{Seeds, fixed};

/// The key file that parties 1 and 3 sign.
fn key_file(dealt: &Dealt, table: &Table<Clear>) -> Vec<u8> {
    let (signers, report, mut meter) = ([1u8, 3], dealt.shares[0].report(), Meter::new(3));
    let mut prepared =
        common::prepare(&mut meter, dealt, table, &signers, 1, Seeds::Fixed("key file"), 0).unwrap();
    for attempt in 0..7u8 {
        let request = |batch: graupel::coordinator::Batch| batch.request_key_file(&[attempt], &report);
        let approve =
            |i: usize, _: &graupel::party::Batch<Clear>| Approval::key_file(&dealt.shares[i], &signers);
        let (next, got) =
            common::session_on(&mut meter, table, &signers, prepared, request, &approve).unwrap();
        prepared = next;
        if let Some(signature) = got {
            return [report, signature].concat();
        }
    }
    panic!("no attempt passes")
}

#[test]
fn a_marked_sharing_signs_its_key_file() {
    let dealt = deal_with(2, 3, &fixed("graupel/key file", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    let (mut file, report) = (key_file(&dealt, &table), dealt.shares[0].report());
    let (form, signature) = (key_file_form(&report), file[report.len()..].to_vec());
    assert!(mldsa::verify_internal(SET, &dealt.group.public_key, &form, &signature));
    let key = ml_dsa::VerifyingKey::<ml_dsa::MlDsa65>::decode(dealt.group.public_key[..].try_into().unwrap());
    assert!(key.verify_internal(&form, &signature[..].try_into().unwrap()));
    let (key, table_hash) = (&dealt.group.public_key, dealt.group.table);
    assert!(file.len() == 5_527 && key_file_holds(key, &table_hash, &file));
    assert!(!key_file_holds(key, &[7; 64], &file), "a reader that knows another table refuses the file");
    file[0] ^= 1;
    assert!(!key_file_holds(key, &table_hash, &file));
    // No application's request gives this M': the forms of FIPS 204 start with 0 or 1.
    assert!(form[0] > 1);
    // The twin: the same signature on another report does not verify.
    let mut other = report.clone();
    other[0] ^= 1;
    assert!(!mldsa::verify_internal(SET, &dealt.group.public_key, &key_file_form(&other), &signature));
}

#[test]
fn an_unmarked_share_refuses_its_key_file() {
    let dealt = deal_with(2, 3, &fixed("graupel/key file", 1), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let marked = &dealt.shares[0];
    assert!(Approval::key_file(marked, &[1, 3]).is_ok());
    let mut bytes = marked.encode().to_vec();
    let last = bytes.len() - 1;
    bytes[last] = 0;
    let unmarked = KeyShare::decode(&bytes).unwrap();
    assert_eq!(Approval::key_file(&unmarked, &[1, 3]).err(), Some(Abort::NotMarked));
}

#[test]
fn a_record_with_zero_keys_or_a_zero_tail_is_refused() {
    let dealt = deal_with(2, 3, &fixed("graupel/key file", 3), &mut |_, _| {});
    let bytes = dealt.shares[1].encode().to_vec();
    let end = bytes.len();
    for k in 0..4 {
        let (mut changed, at) = (bytes.clone(), end - 137 - 32 * (4 - k));
        changed[at..at + 32].fill(0);
        assert_eq!(KeyShare::decode(&changed).is_ok(), k == 1);
        changed[at + 31] = 1;
        assert!(KeyShare::decode(&changed).is_ok());
        (changed[at], changed[at + 31]) = (1, 0);
        assert!(KeyShare::decode(&changed).is_ok());
    }
    // Zeros that reach the first byte of the committee's hash, the coin key in part, and the share.
    for (back, loads) in [(128, true), (129, false), (140, false), (1_000, false)] {
        let mut changed = bytes.clone();
        changed[end - back..].fill(0);
        assert_eq!(KeyShare::decode(&changed).is_ok(), loads);
    }
}

#[test]
fn a_sealed_record_reads_whole_or_not_at_all() {
    let dealt = deal_with(2, 3, &fixed("graupel/key file", 3), &mut |_, _| {});
    let record = dealt.shares[1].encode();
    let sealed = stored::seal(&record);
    assert!(stored::open(&sealed).unwrap() == &record[..] && dealt.shares[1].sealed() == sealed);
    assert!(KeyShare::unseal(&sealed).is_ok() && KeyShare::unseal(&record).is_err());
    for at in [0, 4_096, record.len() - 200, record.len() - 8, record.len() + 24] {
        let mut hole = sealed.clone();
        hole[at..at + 8].fill(0);
        assert_eq!(KeyShare::unseal(&hole).err(), Some(Abort::Malformed));
    }
    assert!(stored::open(&sealed[..31]).is_err() && stored::open(&sealed[1..]).is_err());
}

/// The same share with another order and with or without the mark, as a caller could build it from public values.
fn edited(share: &KeyShare, order: u64, mark: u8) -> KeyShare {
    let mut bytes = share.encode().to_vec();
    let tail = bytes.len() - (8 + 64 + 64 + 1);
    bytes[tail..tail + 8].copy_from_slice(&order.to_le_bytes());
    *bytes.last_mut().unwrap() = mark;
    KeyShare::decode(&bytes).unwrap()
}

#[test]
fn a_dealer_writes_its_handle_order_and_origin_one_way() {
    let dealt = deal_with(2, 3, &fixed("graupel/key file", 3), &mut |_, _| {});
    let record = dealt.shares[1].encode();
    assert!(KeyShare::unseal_dealt(&stored::seal(&record)).is_ok());
    assert!(KeyShare::unseal_dealt(&[&record[..], &[0; 32]].concat()).is_err());
    for at in [0, record.len() - 137, record.len() - 130, record.len() - 2] {
        let mut changed = record.clone();
        changed[at] ^= 1;
        assert!(KeyShare::unseal(&stored::seal(&changed)).is_ok());
        assert_eq!(KeyShare::unseal_dealt(&stored::seal(&changed)).err(), Some(Abort::Malformed));
    }
}

#[test]
fn a_key_file_retires_lower_orders_of_its_own_key_alone() {
    let deal = |index| {
        deal_with(2, 3, &fixed("graupel/key file", index), &mut |secrets, table| {
            table.extend_from_slice(&clear::part(secrets))
        })
    };
    let (mut dealt, mut other, bare) = (deal(0), deal(1), deal(0));
    dealt.register(&[7; 64]);
    other.register(&[7; 64]);
    dealt.shares = Vec::from_iter(dealt.shares.iter().map(|share| edited(share, 256, 1)));
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    let mut file = key_file(&dealt, &table);
    for (order, retired) in [(0, true), (255, true), (256, false), (257, false)] {
        assert_eq!(edited(&dealt.shares[1], order, 0).retired_by(&file), retired);
    }
    assert!(!other.shares[1].retired_by(&file) && !bare.shares[1].retired_by(&file));
    assert_eq!(stored::file_order(&dealt.group.public_key, &dealt.group.table, &file), Some(256));
    file[1] += 1;
    assert!(!edited(&dealt.shares[1], 0, 0).retired_by(&file));
}

#[test]
fn a_batch_signs_the_report_of_its_own_share_alone() {
    let mut dealt = deal_with(2, 3, &fixed("graupel/key file", 2), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    let signers = [1u8, 3];
    let refusal = |dealt: &Dealt, approved: &KeyShare| {
        let prepared =
            common::prepare(&mut Meter::new(3), dealt, &table, &signers, 1, Seeds::Fixed("own report"), 0)
                .unwrap();
        let request = prepared.coordinator.request_key_file(&[0], &approved.report()).unwrap().1;
        let party = prepared.parties.into_iter().next().unwrap();
        let approval = Approval::key_file(approved, &signers).unwrap();
        party.open_w(&request, &approval).err().map(|refused| refused.abort)
    };
    // The twin serves the report of the marked share that started the batch; a report of another order is refused.
    let (own, other) = (edited(&dealt.shares[0], 0, 1), edited(&dealt.shares[0], u64::MAX, 1));
    assert_eq!(refusal(&dealt, &own), None);
    assert_eq!(refusal(&dealt, &other), Some(Abort::NotApproved));
    // A batch whose share has no mark serves no key file, though the approval came from a marked copy.
    dealt.shares[0] = edited(&dealt.shares[0], 0, 0);
    assert_eq!(refusal(&dealt, &own), Some(Abort::NotMarked));
}
