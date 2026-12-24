//! The share of fresh keys that pass the key check, on each rest of each party.
//! Run: cargo run --release -p glaze-helped --example keys [KEYS] [N ...], for the rows with these numbers of holders.
#[allow(dead_code)]
#[path = "../tests/common/keys.rs"]
mod keys;

use glaze_helped::pieces::{Held, Laws};
use glaze_helped::rows::ROWS;
use pingo::{hash, params, shape};
use rayon::prelude::*;

fn main() {
    let given: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("a number")).collect();
    let count = given.first().copied().unwrap_or(100);
    for row in
        ROWS.iter().filter(|r| if given.len() > 1 { given[1..].contains(&r.base.n) } else { r.base.n <= 7 })
    {
        let (plan, laws, d) = (keys::plan(row), Laws::new(row), params::derive(&row.base));
        let groups = plan.seeded().unwrap();
        let passes = |&key: &u32| {
            let name = hash::digest("pingo/helped-trial", &[&plan.bytes(), &key.to_le_bytes()]);
            let mut seeds = vec![0; 32 * groups.len()];
            hash::xof("pingo/helped-trial-seeds", &[&name]).squeeze(&mut seeds);
            let held = Held { sid: &name, salt: &name, groups: &groups, seeds: &seeds };
            (0..row.base.n).all(|i| {
                let drawn = laws.draw(&plan, held, i, &plan.rests(i).unwrap()).unwrap();
                drawn.good && drawn.shares.iter().all(|s| shape::check(&d, &s.1, row.scale()).is_ok())
            })
        };
        let passed = (0..count as u32).into_par_iter().filter(passes).count();
        let (b, law) = (row.base, if row.stock { "stock" } else { "Gaussian" });
        println!(
            "{:?}, {law}, {} of {}, {} active: {passed} of {count} pass",
            row.kind,
            b.f + 1,
            b.n,
            b.active
        );
    }
}
