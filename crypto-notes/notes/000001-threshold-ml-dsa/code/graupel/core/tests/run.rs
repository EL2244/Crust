//! A whole run of honest signers on the engine in the clear. tests/cheating.rs holds the runs with cheaters.
mod common;

use common::clear::{self, Clear};
use graupel::dealer::{Dealt, deal_with};
use graupel::table::Table;
use harness::meter::{Meter, Phase};
use harness::seed::{Seeds, fixed};
use std::sync::OnceLock;

/// One key of 3 of 5 on the engine in the clear, shared by the tests.
fn key() -> &'static (Dealt, Table<Clear>) {
    static KEY: OnceLock<(Dealt, Table<Clear>)> = OnceLock::new();
    KEY.get_or_init(|| {
        let dealt = deal_with(3, 5, &fixed("graupel/clear key", 0), &mut |secrets, table| {
            table.extend_from_slice(&clear::part(secrets))
        });
        let table = Table::load_with(&dealt.table, Clear::load).expect("the table loads");
        assert_eq!(*table.hash(), dealt.group.table);
        (dealt, table)
    })
}

#[test]
fn honest_signers_make_stock_signatures() {
    let (dealt, table) = key();
    let signatures =
        common::run(&mut Meter::new(5), dealt, table, &[1, 3, 5], 3, Seeds::Fixed("honest")).unwrap();
    assert!(signatures.len() >= 3);
}

#[test]
fn a_run_that_cannot_sign_ends() {
    let ((dealt, table), mut meter) = (key(), Meter::new(5));
    // Each returned value is false, so each lock stays shut.
    meter.tamper(|hop, mut bytes| {
        if (hop.phase, hop.step, hop.from_party) == (Phase::Online, 2, false) {
            bytes.iter_mut().take(1).for_each(|byte| *byte ^= 1);
        }
        Some(bytes)
    });
    let ended = common::run(&mut meter, dealt, table, &[1, 3, 5], 1, Seeds::Fixed("honest"));
    assert_eq!((ended, meter.of(Phase::Offline).begun), (Err("too few signatures".into()), 9));
}
