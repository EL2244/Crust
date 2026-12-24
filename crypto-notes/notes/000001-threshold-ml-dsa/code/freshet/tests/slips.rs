//! Tests over lists that must read each place, and refusals with one cause.
mod common;
mod support;
use common::*;
use freshet::prepare::coordinator::{Checking, Fault};
use freshet::prepare::party::{Plan, hello};
use freshet::prepare::shape::KEY_BODY_LEN;
use freshet::prepare::values::same;
use freshet::table::ENTRY_LEN;
use freshet::{Abort, Claim, Members, PK_LEN, Table, stored};
use harness::Meter;
use harness::seed::Seeds;
use support::*;

fn seven() -> Committee {
    committee(7, Seeds::Fixed("slips"))
}

/// The first refusal in a run in which the request of one step to party 1 is changed.
fn refused(run: &Run, step: usize, change: impl Fn(&mut Vec<u8>) + 'static) -> (usize, Abort) {
    let mut meter = Meter::new(7);
    meter.tamper(move |hop, mut m| {
        if (hop.step, hop.party, hop.from_party) == (step, 0, false) {
            change(&mut m);
        }
        Some(m)
    });
    let _ = prepare(&mut meter, &seven(), run);
    REFUSALS.take()[0]
}

#[test]
fn a_fault_before_the_last_place_is_found() {
    let c = seven();
    let (g, shape, s) = (group(&c), shape(7, 4, 2, 1), &c.setting);
    let first = 7 + g.shown_join_len();
    let run = Run { shifts: 4, ..Run::new(&c, shape.clone()) };
    assert_eq!(refused(&run, DEAL, move |m| m[first - 1] ^= 1), (1, Abort::Signature));

    let sums = vec![0; KEY_BODY_LEN * shape.keys()];
    let plan = |sums: &[u8], passing: &[u8]| {
        Plan::decode(&g, &shape, &[1, 2, 3, 4, 5, 6], &[sums, &[1, 2, 3], passing].concat()).err()
    };
    let high = [&[0xff; 3][..], &sums[3..]].concat();
    assert_eq!(plan(&sums, &[1, 2, 3, 4, 5]), None);
    assert_eq!(plan(&sums, &[1, 2, 3, 4, 4, 5]), Some(Abort::Dealers));
    assert_eq!(plan(&high, &[1, 2, 3, 4, 5]), Some(Abort::Malformed));

    let keys =
        Vec::from_iter([0, 0, 2, 3, 4, 5, 6].iter().flat_map(|&i| c.identities[i].public_key().to_vec()));
    assert_eq!(keys.len(), 7 * PK_LEN);
    assert_eq!(Members::new(s, &FRAME, &keys).err(), Some(Abort::Members));

    let session = session(&c, 7, 4);
    let mut table = session.table.bytes().to_vec();
    let base = table.len() - ENTRY_LEN * 7 - s.t;
    table.swap(base, base + 1);
    assert_eq!(Table::decode(s, &table).err(), Some(Abort::Malformed));
}

#[test]
fn two_differences_do_not_cancel() {
    assert!(!same(&[1, 1], &[0, 0]));
    let session = session(&seven(), 7, 4);
    let mut kept = stored::seal_bytes(session.holdings[0].bytes());
    let end = kept.len();
    (end - 2..end).for_each(|k| kept[k] ^= 1);
    assert_eq!(stored::load(&session.table, 1, &kept).err(), Some(Abort::Malformed));
}

#[test]
fn one_cause_suffices_for_a_refusal() {
    let c = seven();
    let (g, shape) = (group(&c), shape(7, 4, 2, 1));
    let all = Run { shifts: 4, ..Run::new(&c, shape.clone()) };
    let run = Run { present: vec![1, 2, 3, 4, 5, 6], slip: Some(("ask", &g)), ..all };
    assert_eq!(refused(&run, SHOW, |m| m.swap(0, 1)), (1, Abort::Dealers));
    assert_eq!(refused(&run, SHOW, |m| m.push(7)), (1, Abort::Dealers));

    let head = vec![0; c.setting.claim_len() + 1];
    assert!(
        Claim::read(&c.setting, b"m", &head[1..]).is_ok() && Claim::read(&c.setting, b"m", &head).is_err()
    );
    assert_eq!(Checking::new(&g, &shape, &[0; 64 * 6], &[]).err(), Some(Fault::Request));
}

#[test]
fn a_greeting_needs_the_number_of_a_member() {
    let g = group(&seven());
    let ends = [0, 1, 7, 8].map(|me| hello(&g, me, &[1; 64], &[2; 32]).err());
    assert_eq!(ends, [Some(Abort::Members), None, None, Some(Abort::Members)]);
}
