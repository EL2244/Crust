//! What Commit costs a signer for each attempt (specs/glaze.md, section 11). On each row a set makes a pool on dealt
//! coins, party 0 commits all blocks, and then it retires them.
//! cargo run --release -p glaze --example commit [-- times]   (five minutes; for times, with the RUSTFLAGS of bench.sh)
//!
//! A line gives, for one attempt, the bytes of the heap that the committed blocks keep, those of the count behind the
//! benchmarks' row store-pool, and those that stay once the blocks are retired. With times it also gives the processor
//! time, as the median, least and most over the blocks. A pool has five blocks or 100 attempts, whichever is more. The
//! rows are those with up to 17 parties and 60 attempts in a block. Centred ones take the true file of the vectors,
//! whose test is not run.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/common/heap.rs"]
mod heap;

use glaze::params::{self, Format, Row};
use glaze::session::{Group, Key, Signer};
use glaze::{dealer, list};
use harness::Meter;
use harness::meter::thread_time;
use harness::seed::Seeds;
use std::sync::Arc;

fn key(row: Row) -> (Arc<Group>, Vec<Key>) {
    let listed = |s| {
        let key = common::Listed::deal(&[row.number], s, 4).ok()?.under_reduced();
        let file = (common::REDUCED, key.assumed(row.number, common::REDUCED));
        Some((Arc::new(key.group(row.number, Some(file)).expect("a group")), key.keys(row.number)))
    };
    let one = |s: u8| match (row.centred(), row.t == row.n) {
        (true, _) => listed(s),
        (_, true) => dealer::deal_for(row, glaze_proof::Params::level192(), &[s; 32]).ok(),
        _ => common::big_key(row, s, 4).ok(),
    };
    (1..9).find_map(one).expect("a key passes its check")
}

fn main() {
    heap::control();
    let times = std::env::args().any(|a| a == "times");
    let plain = params::ROWS.into_iter().chain(params::ROWS_65_GROUPS).chain(params::ROWS_87);
    for row in
        plain.chain(list::ROWS.into_iter().filter(Row::centred)).filter(|r| r.n <= 17 && r.per_block <= 60)
    {
        let ((group, keys), seeds) = (key(row), Seeds::Fixed("commit"));
        let blocks = 100usize.div_ceil(row.per_block).max(5);
        let (set, attempts) = (Vec::from_iter(0..row.signers), (blocks * row.per_block) as f64);
        let mut signers = Vec::from_iter(keys.into_iter().map(|k| Signer::new(group.clone(), k)));
        let pool = common::prepare(&mut Meter::new(row.n), &group, &mut signers, &set, blocks, seeds, 0);
        let (id, mut spent) = (pool.expect("a pool").id, vec![0.0; blocks]);
        let before = heap::held();
        for b in 0..blocks {
            let (request, fresh) =
                ([&id[..], &(b as u16).to_le_bytes()].concat(), seeds.get("commit", 0, b as u64));
            let (reply, time) = thread_time(|| signers[0].commit(&request, &fresh));
            reply.expect("a commitment");
            spent[b] = 1e3 * time / row.per_block as f64;
        }
        let kept = heap::held() - before;
        (0..blocks).for_each(|b| signers[0].retire(b).expect("a block"));
        let left = heap::held() as f64 - before as f64;
        let counted = common::pool_bytes(&group, blocks, blocks) - common::pool_bytes(&group, blocks, 0);
        spent.sort_by(f64::total_cmp);
        println!(
            "ML-DSA-{}, {} of {}, {} sign, {}, blocks of {}; an attempt keeps {:.0} B, by count {:.0} B, retired {:.0} B{}",
            if row.format == Format::MlDsa87 { 87 } else { 65 },
            row.t,
            row.n,
            row.signers,
            if row.centred() {
                format!("centred row {}", row.number)
            } else {
                format!("B = {}", row.b as f64 / 1e4)
            },
            row.per_block,
            kept as f64 / attempts,
            counted as f64 / attempts,
            left / attempts,
            match times {
                true =>
                    format!("; {:.2} ms ({:.2} to {:.2})", spent[blocks / 2], spent[0], spent[blocks - 1]),
                false => String::new(),
            }
        );
    }
}
