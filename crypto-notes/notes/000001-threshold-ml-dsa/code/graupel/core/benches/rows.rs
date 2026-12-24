//! Rows of costs at the common cells, on the homomorphic engine. Each cell deals a key, loads its table, and signs on
//! whole batches of one block, one attempt a session. Parties start threads (the engine's), so they run one after
//! another and each call is timed by the whole process. Each signer evaluates each block and holds its own ciphertexts.
//! The row store-pool is what a ready batch holds in a signer's memory.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/common/held.rs"]
mod held;

use common::memo::Memo;
use graupel::dealer::deal;
use graupel::engine::Fhe;
use graupel::table::Table;
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};

#[global_allocator]
static COUNTING: held::Counting = held::Counting;

fn main() {
    let quick = bench::quick();
    let repeats = if quick { 1 } else { 2 };
    let cells = [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)];
    let threads = if cfg!(feature = "parallel") { bench::threads() } else { 1 };
    for (t, n) in bench::cells(&cells) {
        // More signatures where they are cheap, so that the mean count of rounds settles.
        let signatures = if quick {
            1
        } else if n <= 10 {
            24
        } else {
            8
        };
        let setting = Setting::new(t, n, t - 1).with("block", 7).with("threads", threads);
        let signers: Vec<u8> = (1..=t as u8).collect();
        let mut meters = Vec::new();
        let (mut table_bytes, mut pool, mut last) = (0, 0, None);
        for repeat in 0..repeats {
            let seeds = Seeds::Run(repeat as u64);
            let dealt = deal(t as u8, n as u8, &seeds.get("dealer", 0, 0));
            let table =
                Table::load_with(&dealt.table, |reader| Fhe::load(&mut |row| reader.row(row)).map(Memo::new))
                    .expect("the dealer's table loads");
            let mut meter = Meter::new(n).with_threaded_parties();
            meter.store(dealt.shares[0].sealed().len());
            table.engine().serve(false);
            let made = common::run(&mut meter, &dealt, &table, &signers, signatures, seeds).unwrap();
            table_bytes = dealt.table.len();
            if repeat == 0 {
                // One more batch, outside the rows on time, which one signer evaluates for all.
                table.engine().serve(true);
                let mut apart = Meter::new(n).with_threaded_parties();
                let ready =
                    common::prepare(&mut apart, &dealt, &table, &signers, 1, seeds, u64::MAX).unwrap();
                table.engine().forget();
                pool = held::held_by_last(ready.parties);
                assert!((held::BLOCK..held::BLOCK + (1 << 20)).contains(&pool), "the ciphertexts count once");
            }
            let message = format!("message {}", made.len() - 1);
            last = Some((dealt.group.public_key, message, made.last().cloned().expect("a signature")));
            meters.push(meter);
        }
        bench::report("graupel", &setting, &meters);
        Row::exact("graupel", &setting, "table-bytes", table_bytes, "B").print();
        Row::exact("graupel", &setting, "store-pool", pool, "B").print();
        Row::exact("graupel", &setting, "verify-bytes", 3_309, "B").print();
        // A stock verification of the last signature, with the key decoded each time.
        let (pk, message, signature) = last.expect("a run");
        assert!(mldsa::verify(mldsa::Set::MlDsa65, &pk, b"", message.as_bytes(), &signature));
        Row::time("graupel", &setting, "verify-time", || {
            mldsa::verify(mldsa::Set::MlDsa65, &pk, b"", message.as_bytes(), &signature)
        })
        .print();
    }
}
