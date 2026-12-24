//! Counts how often an attempt gives a signature on the homomorphic engine, over several dealt keys, and reports the
//! largest noise bounds of the blocks that pass, beside their thresholds, and the count of blocks that fail.
//!
//! Usage: cargo run --release -p graupel --example accept -- KEYS BLOCKS T [FIRST]. Each of KEYS keys (dealt from the
//! seeds FIRST, FIRST + 1, ...) signs on BLOCKS batches of one block with signers 1 to T, all seven attempts of each.
#[path = "../tests/common/mod.rs"]
mod common;

use common::memo::Memo;
use graupel::Abort;
use graupel::dealer::deal;
use graupel::engine::Fhe;
use graupel::table::Table;
use harness::Meter;
use harness::seed::Seeds;

/// The thresholds on the bounds of u, of E + r and of the one-hot cell, as log2 of a fraction of the modulus. The norm
/// of the nonce's eleven bounds has the threshold -121.5.
const THRESHOLDS: [f64; 4] = [-104.3, -120.5, -123.0, -121.5];

fn main() {
    let arg = |i: usize, or: u64| std::env::args().nth(i).map_or(or, |x| x.parse().unwrap());
    let (keys, blocks, t, first) = (arg(1, 1), arg(2, 10), arg(3, 2) as u8, arg(4, 0));
    let signers: Vec<u8> = (1..=t).collect();
    let (mut attempts, mut signatures, mut refused) = (0u64, 0u64, 0u64);
    let mut most = [f64::NEG_INFINITY; 4];
    for key in first..first + keys {
        let dealt = deal(t, t + 1, &Seeds::Run(key).get("dealer", 0, 0));
        let table =
            Table::load_with(&dealt.table, |r| Fhe::load(&mut |row| r.row(row)).map(Memo::new)).unwrap();
        let (key_attempts, key_signatures) = (attempts, signatures);
        for b in 0..blocks {
            let mut meter = Meter::new(t as usize + 1).with_threaded_parties();
            let mut prepared =
                match common::prepare(&mut meter, &dealt, &table, &signers, 1, Seeds::Run(key), b) {
                    Ok(prepared) => prepared,
                    Err(e) if e.contains(&format!("{:?}", Abort::NoiseTooLarge)) => {
                        refused += 1;
                        continue;
                    }
                    Err(e) => panic!("{e}"),
                };
            for attempt in 0..7u8 {
                let message = format!("key {key} block {b} attempt {attempt}");
                let (next, signature) =
                    common::session(&mut meter, &table, &signers, prepared, attempt, message.as_bytes())
                        .unwrap();
                prepared = next;
                attempts += 1;
                if let Some(signature) = signature {
                    harness::stock::assert_verifies(
                        &dealt.group.public_key,
                        b"",
                        message.as_bytes(),
                        &signature,
                    );
                    signatures += 1;
                }
            }
            let bounds = common::memo::last_bounds(table.engine());
            for k in 0..7 {
                let of = |i: usize| bounds[14 * k + i].log2();
                let norm: f64 = (3..14).map(|i| bounds[14 * k + i].powi(2)).sum::<f64>().sqrt();
                for (m, x) in most.iter_mut().zip([of(0), of(1), of(2), norm.log2()]) {
                    *m = m.max(x);
                }
            }
        }
        println!(
            "key {key} at T = {t}: {} signatures of {} attempts",
            signatures - key_signatures,
            attempts - key_attempts
        );
    }
    let rate = signatures as f64 / attempts as f64;
    let spread = (rate * (1.0 - rate) / attempts as f64).sqrt();
    println!(
        "T = {t}, {keys} keys: {signatures} signatures of {attempts} attempts, rate {rate:.4} +- {spread:.4} (one \
         standard error); blocks refused for their bounds: {refused}"
    );
    println!(
        "largest log2 bounds: u {:.2}, E + r {:.2}, cell {:.2}, nonce's norm {:.2}; thresholds {:?}",
        most[0], most[1], most[2], most[3], THRESHOLDS
    );
}
