//! Altered messages cause no panic and no false signature: each change is refused, ends a run with no signature, or
//! is borne by a run that still gives a stock signature.
mod common;

use common::clear::{self, Clear};
use graupel::dealer::{Dealt, deal_with};
use graupel::table::Table;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::fixed;
use harness::stock::assert_verifies;
use std::sync::OnceLock;

#[global_allocator]
static WATCH: Watch = Watch;

/// One key of 2 of 3 on the engine in the clear, dealt once.
fn key() -> &'static (Dealt, Table<Clear>) {
    static KEY: OnceLock<(Dealt, Table<Clear>)> = OnceLock::new();
    KEY.get_or_init(|| {
        let dealt = deal_with(2, 3, &fixed("graupel/hostile key", 0), &mut |secrets, table| {
            table.extend_from_slice(&clear::part(secrets))
        });
        let table = Table::load_with(&dealt.table, Clear::load).expect("the table loads");
        (dealt, table)
    })
}

#[test]
fn signing_refuses_or_bears_each_change() {
    let (dealt, table) = key();
    // A run ends at its first signature, so that a replay is short and the campaign reaches more of its cases.
    let run = |meter: &mut Meter, seeds| {
        let mut prepared = common::prepare(meter, dealt, table, &[1, 2], 1, seeds, 0)?;
        for attempt in 0..graupel_fhe::ATTEMPTS as u8 {
            let (next, signature) = common::session(meter, table, &[1, 2], prepared, attempt, b"a message")?;
            if let Some(signature) = signature {
                assert_verifies(&dealt.group.public_key, b"", b"a message", &signature);
                break;
            }
            prepared = next;
        }
        Ok::<(), String>(())
    };
    campaign(|| Meter::new(3), run).assert_clean();
}
