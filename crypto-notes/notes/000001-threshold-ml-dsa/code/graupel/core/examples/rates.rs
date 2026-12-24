//! Counts how attempts end, over many dealt keys, for calc/graupel/rates.py. The plaintexts of each block come from
//! the model of graupel-fhe and the dealer's seed values, so the verdict of the test is known for each attempt.
//!
//! Usage: cargo run --release -p graupel --example rates -- fhe|clear T KEYS BLOCKS FIRST. Each of KEYS keys (dealt
//! from the seeds FIRST, FIRST + 1, ...) signs on BLOCKS batches of one block with signers 1 to T, all seven attempts
//! of each. It prints one line for each key, whose fields rates.py names.
#[path = "../tests/common/mod.rs"]
mod common;

use common::clear::{self, Clear};
use common::memo::{Memo, last_bounds, last_vectors};
use common::{LAST_V, OUTCOMES, Outcome, prepare, session};
use graupel::Abort;
use graupel::dealer::{Dealt, Secrets, correlate, deal, deal_with};
use graupel::engine::{Engine, Fhe};
use graupel::gate::{CELLS, range, refused_cells};
use graupel::table::Table;
use graupel_fhe::model::Model;
use graupel_fhe::opening::ROW;
use graupel_fhe::{ATTEMPTS, RATIO};
use harness::Meter;
use harness::seed::Seeds;

/// The deviation of the nonce's part on s1, and the factor that takes x to this part.
const DEVIATION: f64 = 86_354.6;
const KAPPA: f64 = 4.727_053;

/// The accepted nonce along its shift c s, in deviations, and the length of this shift. The first has mean zero if
/// the test does its work, and the mean of the second if nothing is refused.
fn lean(x: &[i64], s: &[i64], signature: &[u8]) -> (f64, f64) {
    let c = mldsa::sample::sample_in_ball(&signature[..48], 49).map(|c| mldsa::ring::centre(c) as i64);
    let along = correlate(&correlate(x, s, RATIO), &c, 1)[0] as f64 * KAPPA / (DEVIATION * DEVIATION);
    let squares = correlate(&correlate(s, s, RATIO * RATIO), &correlate(&c, &c, 1), 1)[0];
    let length = (squares as f64).sqrt() / DEVIATION;
    (along / length + length, length)
}

fn count<E: Engine + Sync>(name: &str, dealt: &Dealt, table: &Table<Memo<E>>, key: u64, t: u8, blocks: u64)
where
    E::Block: Clone + Send,
    E::Attempt: Send + Sync,
{
    let secrets = Secrets::draw(&Seeds::Run(key).get("dealer", 0, 0));
    let (model, signers) = (Model::new(&secrets.seed_values), Vec::from_iter(1..=t));
    // Blocks refused, attempts, no pick, passed, signed, passed and unfit, passed and shut, refused and opened,
    // neighbours in a block that both passed, and such pairs.
    let mut tally = [0u64; 10];
    let (mut places, mut ranges) = ([0u64; ATTEMPTS], [0u64; CELLS]);
    let (mut leans, mut lengths, mut squares) = (0.0, 0.0, 0.0);
    let mut most = [f64::NEG_INFINITY; 4];
    for b in 0..blocks {
        let mut meter = Meter::new(t as usize + 1).with_threaded_parties();
        let mut prepared = match prepare(&mut meter, dealt, table, &signers, 1, Seeds::Run(key), b) {
            Ok(prepared) => prepared,
            Err(e) if e.contains(&format!("{:?}", Abort::NoiseTooLarge)) => {
                tally[0] += 1;
                continue;
            }
            Err(e) => panic!("{e}"),
        };
        let (plain, bounds) = (model.block(&last_vectors(table.engine())), last_bounds(table.engine()));
        let mut before: Option<bool> = None;
        for (k, plain) in plain.iter().enumerate() {
            *OUTCOMES.lock().unwrap() = [0; 4];
            let message = format!("key {key} block {b} attempt {k}");
            let (next, signature) =
                session(&mut meter, table, &signers, prepared, k as u8, message.as_bytes()).unwrap();
            prepared = next;
            let ended = |how: Outcome| OUTCOMES.lock().unwrap()[how as usize] == 1;
            tally[1] += 1;
            squares += plain.x.iter().map(|&x| (x * x) as f64).sum::<f64>() / (11 * ROW) as f64;
            let norm: f64 = (3..14).map(|i| bounds[14 * k + i].powi(2)).sum::<f64>().sqrt();
            let found = [bounds[14 * k], bounds[14 * k + 1], bounds[14 * k + 2], norm];
            most.iter_mut().zip(found).for_each(|(m, x)| *m = m.max(x.log2()));
            if ended(Outcome::NoPick) {
                tally[2] += 1;
                before = None;
                continue;
            }
            let v = LAST_V.lock().unwrap()[0];
            let (passed, shut) = (!refused_cells(v)[plain.cell], ended(Outcome::LockShut));
            ranges[range(v)] += 1;
            places[k] += passed as u64;
            tally[3] += passed as u64;
            tally[5] += (passed && ended(Outcome::OutOfBounds)) as u64;
            tally[6] += (passed && shut) as u64;
            tally[7] += (!passed && !shut) as u64;
            if let Some(before) = before.replace(passed) {
                tally[8] += (before && passed) as u64;
                tally[9] += 1;
            }
            if let Some(signature) = signature {
                harness::stock::assert_verifies(&dealt.group.public_key, b"", message.as_bytes(), &signature);
                let (lean, length) = lean(&plain.x, &secrets.signing, &signature);
                (leans, lengths) = (leans + lean, lengths + length);
                tally[4] += 1;
            }
        }
    }
    let whole = |list: &[u64]| list.iter().map(u64::to_string).collect::<Vec<_>>().join(" ");
    let width = KAPPA * (squares / tally[1] as f64).sqrt();
    println!(
        "{name} {t} {key} {blocks} | {} | {} | {} | {leans:.3} {lengths:.3} {width:.1} | {:.2} {:.2} {:.2} {:.2}",
        whole(&tally),
        whole(&places),
        whole(&ranges),
        most[0],
        most[1],
        most[2],
        most[3]
    );
}

fn main() {
    let words: Vec<String> = std::env::args().collect();
    assert!(
        words.len() == 6 && ["fhe", "clear"].contains(&words[1].as_str()),
        "use: rates fhe|clear T KEYS BLOCKS FIRST"
    );
    let number = |i: usize| words[i].parse::<u64>().expect("a number");
    let (t, keys, blocks, first) = (number(2) as u8, number(3), number(4), number(5));
    let parties = (t + 1).min(128);
    for key in first..first + keys {
        let seed = Seeds::Run(key).get("dealer", 0, 0);
        if words[1] == "fhe" {
            let dealt = deal(t, parties, &seed);
            let table = Table::load_with(&dealt.table, |r| Fhe::load(&mut |row| r.row(row)).map(Memo::new));
            count("fhe", &dealt, &table.unwrap(), key, t, blocks);
        } else {
            let dealt =
                deal_with(t, parties, &seed, &mut |s, table| table.extend_from_slice(&clear::part(s)));
            let table = Table::load_with(&dealt.table, |r| Clear::load(r).map(Memo::new));
            count("clear", &dealt, &table.unwrap(), key, t, blocks);
        }
    }
}
