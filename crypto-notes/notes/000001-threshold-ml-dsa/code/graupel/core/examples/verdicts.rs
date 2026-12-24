//! Compares, on the homomorphic engine, each attempt's outcome with the verdict of the gate in the clear: the block's
//! plaintext values come from the model of graupel-fhe and the dealer's seed values, and the gate's verdict from the
//! returned v' and the mask's cell. A passed attempt whose lock stays shut, or a refused one that signs, is a
//! fault of the engine or of the lock. A passed attempt also gives no signature if z or the hints do not fit.
//!
//! Usage: cargo run --release -p graupel --example verdicts -- KEYS BLOCKS [FIRST]
#[path = "../tests/common/mod.rs"]
mod common;

use common::memo::{Memo, last_vectors};
use common::{LAST_V, OUTCOMES, Outcome, prepare, session};
use graupel::dealer::{Secrets, deal};
use graupel::engine::Fhe;
use graupel::gate::refused_cells;
use graupel::table::Table;
use graupel_fhe::model::Model;
use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let arg = |i: usize, or: u64| std::env::args().nth(i).map_or(or, |x| x.parse().unwrap());
    let (keys, blocks, first) = (arg(1, 1), arg(2, 10), arg(3, 300));
    let signers = [1u8, 2];
    // [gate passed and signed, passed and unsigned, refused and signed, refused and unsigned, no pick]
    let mut tally = [0u64; 5];
    for key in first..first + keys {
        let seed = Seeds::Run(key).get("dealer", 0, 0);
        let dealt = deal(2, 3, &seed);
        let model = Model::new(&Secrets::draw(&seed).seed_values);
        let table =
            Table::load_with(&dealt.table, |r| Fhe::load(&mut |row| r.row(row)).map(Memo::new)).unwrap();
        for b in 0..blocks {
            let mut meter = Meter::new(3).with_threaded_parties();
            let mut prepared = prepare(&mut meter, &dealt, &table, &signers, 1, Seeds::Run(key), b).unwrap();
            let clear = model.block(&last_vectors(table.engine()));
            for attempt in 0..7u8 {
                let before = *OUTCOMES.lock().unwrap();
                let message = format!("key {key} block {b} attempt {attempt}");
                let (next, signature) =
                    session(&mut meter, &table, &signers, prepared, attempt, message.as_bytes()).unwrap();
                prepared = next;
                let after = *OUTCOMES.lock().unwrap();
                if after[Outcome::NoPick as usize] > before[Outcome::NoPick as usize] {
                    tally[4] += 1;
                    continue;
                }
                let v = LAST_V.lock().unwrap()[0];
                let refused = refused_cells(v)[clear[attempt as usize].cell];
                tally[2 * refused as usize + signature.is_none() as usize] += 1;
                if refused == signature.is_some() {
                    let cause = if after[Outcome::LockShut as usize] > before[Outcome::LockShut as usize] {
                        "the lock stayed shut"
                    } else if after[Outcome::OutOfBounds as usize] > before[Outcome::OutOfBounds as usize] {
                        "z or the hints out of bounds"
                    } else {
                        "a signature"
                    };
                    println!(
                        "key {key} block {b} attempt {attempt}: gate refused {refused}, outcome: {cause}"
                    );
                }
            }
        }
        println!(
            "after key {key}: [passed and signed, passed and unsigned, refused and signed, refused and unsigned, no pick] = {tally:?}"
        );
    }
}
