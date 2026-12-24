//! Altered messages cause no panic and no false share: each change is refused, or the new parties end with true shares.
#[path = "../../core/tests/common/mod.rs"]
mod common;
#[path = "common/mod.rs"]
mod resharing;

use common::clear::{self, Clear};
use graupel::dealer::{Dealt, deal_with};
use graupel::key::{GroupKey, KeyShare};
use graupel::sharing::{self, SHARE_BYTES, lagrange};
use graupel::table::Table;
use graupel_fhe::opening::{DEGREE, Ring, Words};
use graupel_reshare::{Committee, kem_public_key};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::fixed;
use std::sync::OnceLock;

#[global_allocator]
static WATCH: Watch = Watch;

/// One key of 2 of 3 on the engine in the clear, dealt once.
fn key() -> &'static (Dealt, Table<Clear>) {
    static KEY: OnceLock<(Dealt, Table<Clear>)> = OnceLock::new();
    KEY.get_or_init(|| {
        let mut dealt = deal_with(2, 3, &fixed("graupel/hostile key", 0), &mut |secrets, table| {
            table.extend_from_slice(&clear::part(secrets))
        });
        // The first committee: threshold 2, order 0, and the ML-KEM keys of hosts 0 to 2.
        let keys = (0..3).map(|k| kem_public_key(&fixed("graupel/hostile host", k))).collect();
        Committee { threshold: 2, order: 0, keys }.register(&mut dealt).unwrap();
        let table = Table::load_with(&dealt.table, Clear::load).expect("the table loads");
        (dealt, table)
    })
}

/// The value at 0 of the polynomial through these shares.
fn opening_key(ring: &Ring, shares: &[KeyShare]) -> Words {
    let points: Vec<u8> = shares.iter().map(KeyShare::party).collect();
    let weights: Vec<_> = points.iter().map(|&a| lagrange(&points, 0, a)).collect();
    let read = |share: &KeyShare| {
        sharing::read(&share.encode()[GroupKey::BYTES + 1..][..SHARE_BYTES], DEGREE).unwrap()
    };
    ring.combine(&shares.iter().map(read).collect::<Vec<_>>(), &weights)
}

#[test]
fn resharing_refuses_or_bears_each_change() {
    let (dealt, table) = key();
    let hosts: Vec<[u8; 64]> = (0..6).map(|k| fixed("graupel/hostile host", k)).collect();
    let new = Committee { threshold: 2, order: 1, keys: hosts[3..].iter().map(kem_public_key).collect() };
    let key = opening_key(table.ring(), &dealt.shares[..2]);
    let run = |meter: &mut Meter, seeds| {
        let (shares, group) = resharing::run(meter, dealt, table, &hosts, &[1, 3], &new, seeds, 0)?;
        if shares.iter().any(|share| *share.group() != group) {
            return Err("the parties hold different handles".to_string());
        }
        // Parties that hold one handle hold true shares.
        assert!(
            opening_key(table.ring(), &shares[..2]) == key && opening_key(table.ring(), &shares[1..]) == key
        );
        Ok(())
    };
    campaign(|| Meter::new(6), run).assert_clean();
}
