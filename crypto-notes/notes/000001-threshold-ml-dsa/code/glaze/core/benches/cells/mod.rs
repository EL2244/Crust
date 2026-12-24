//! The cells of Glaze on plain rows, for coins from a dealer or from the engine.
pub mod measure;
#[path = "../../tests/common/sets.rs"]
mod sets;

use crate::common;
use glaze::dealer;
use glaze::key::{Rest, Tested};
use glaze::params::{self, Format};
use glaze::session::{Group, Key};
use harness::seed::Seeds;
use harness::{Row, Setting, bench};
use measure::{Runs, Source, number};

fn threads() -> usize {
    number("threads").unwrap_or(8)
}

/// Whether the key of this seed passes the check on all signer sets of the group's row.
fn passes(g: &Group, seed: u8) -> bool {
    sets::all_pass(g.row(), seed, g.centre().as_deref(), threads()).is_some()
}

/// Runs the cells that the arguments name.
pub fn run(source: &Source) {
    let repeats =
        number("repeats").unwrap_or(if bench::quick() || source.attempts.is_some() { 1 } else { 3 });
    let signatures = number("signatures").unwrap_or(if bench::quick() { 2 } else { 20 });
    for (t, n) in bench::cells(&[(5, 7), (7, 10), (9, 13), (11, 15), (8, 8), (12, 12)]) {
        let (row, form) = (params::row(t, n).expect("a row"), if t == n { "dealt" } else { "groups" });
        let setting = Setting::new(t, n, t - 1).with("bits", 192).with_text("coins", source.name);
        let (setting, mut runs) = (setting.with_text("key", form), Runs::default());
        for r in 0..repeats {
            let (proof, seeds) = (glaze_proof::Params::level192(), Seeds::Run(r as u64));
            let whole = |s: u8| dealer::deal(t, n, proof, &seeds.get("deal", 0, s as u64)).ok();
            let seed = |s| r as u8 * 16 + s;
            let big = |s| common::big_key(row, seed(s), threads()).ok().filter(|k| passes(&k.0, seed(s)));
            let found = (0..8).find_map(|s| if t == n { whole(s) } else { big(s) });
            let (group, keys) = found.expect("a key passes its check");
            runs.add(source, &group, keys, signatures, r as u64);
        }
        runs.report("glaze", setting.clone(), row.per_block);
        // The count of dealt keys whose rests pass the key check in every signer set, over fresh seeds.
        if t != n && !bench::quick() && source.attempts.is_none() {
            let tries = if t < 9 { 10 } else { 3 };
            let passed =
                (0..tries).filter_map(|s| sets::all_pass(&row, 200 + s as u8, None, threads())).count();
            let setting = setting.with("of", tries).with_text("sets", "all");
            Row::exact("glaze", &setting, "key-check-passes", passed, "count").print();
        }
    }
    levers(source);
}

/// A copy of a key, for another repeat of the same run.
fn copy(k: &Key) -> Key {
    let (t, rest) = (&k.tested, Rest { x: k.tested.rest.x.clone(), scale: k.tested.rest.scale });
    let (kappa, inverse, phi) = (t.kappa, t.inverse, t.phi);
    let (variances, wide, row, bound, l) = (t.variances, t.wide, t.row, t.bound, t.l);
    Key {
        id: k.id,
        share: k.share.clone(),
        scale: k.scale,
        tested: Box::new(Tested { rest, kappa, inverse, phi, variances, wide, row, bound, l }),
        pairs: k.pairs.clone(),
        set: k.set.clone(),
        group: k.group,
        list: None,
    }
}

/// Rows on group keys at 13 of 19 and 17 of 25 (ideas/test-hidden/glaze-87.md, ideas/test-hidden/glaze-more-signers.md): for each cell and
/// format, one key or as many as keys= names, each dealt from its own seed and signed by its first T parties and by
/// all N, with cells of 11 bits and no centred row. Each key runs once, or twice if it is alone and coins are dealt.
fn levers(source: &Source) {
    let args: Vec<String> = std::env::args().collect();
    let (key_count, all) = (number("keys").unwrap_or(1), args.contains(&"check=all".into()));
    assert!(key_count <= 41, "each key takes four seeds of one byte");
    for (t, n) in [(13, 19), (17, 25)] {
        if !args.contains(&format!("{t}-of-{n}")) {
            continue;
        }
        for format in [Format::MlDsa65, Format::MlDsa87] {
            let (tag, design, widths) = match format {
                Format::MlDsa65 => (65, "glaze", params::WIDTHS_65),
                Format::MlDsa87 => (87, "glaze-87", params::WIDTHS_RIME_87),
            };
            if number("format").is_some_and(|f| f != tag) {
                continue;
            }
            // At 17 of 25 on ML-DSA-65 exactly T signers would need B = 0.170, outside the proof's range, so 18 sign.
            let fewest = if format == Format::MlDsa65 && t == 17 { 18 } else { t };
            let rows: Vec<params::Row> = [fewest, n]
                .iter()
                .map(|&s| params::find(format, t, n, s, widths, 11).expect("a row"))
                .filter(|r| number("signers").is_none_or(|s| s == r.signers))
                .collect();
            if rows.is_empty() {
                continue;
            }
            let once = key_count > 1 || source.attempts.is_some();
            let repeats = number("repeats").unwrap_or(if once { 1 } else { 2 });
            let signatures =
                number("signatures").unwrap_or(if format == Format::MlDsa65 && t == 17 { 5 } else { 10 });
            let mut runs: Vec<Runs> = rows.iter().map(|_| Runs::default()).collect();
            let mut tried = vec![[0; 2]; rows.len()];
            for key in 0..key_count {
                let start = std::time::Instant::now();
                let mut deal = |seed| {
                    let keys = common::big_keys(&rows, seed, threads()).ok();
                    let check = |x: usize| match &keys {
                        Some(keys) => passes(&keys[x].0, seed),
                        None => common::big_key(rows[x], seed, threads()).is_ok_and(|k| passes(&k.0, seed)),
                    };
                    (!all || sets::tally(&mut tried, check)).then_some(keys).flatten()
                };
                let keys = (0..4).find_map(|s| deal(90 + 4 * key as u8 + s)).expect("a key passes its check");
                let spent = start.elapsed().as_secs_f64();
                eprintln!("{t} of {n}, ML-DSA-{tag}: key {key} dealt in {spent:.0} s");
                for (x, (group, keys)) in keys.into_iter().enumerate() {
                    for r in 0..repeats {
                        // The two sizes share a key, so each has seeds of its own.
                        let run = (1000 * rows[x].signers + key * repeats + r) as u64;
                        runs[x].add(source, &group, keys.iter().map(copy).collect(), signatures, run);
                    }
                }
            }
            let setting = |signers| {
                let sized = Setting::new(t, n, t - 1).with("signers", signers).with("keys", key_count);
                let named = sized.with("bits", 192).with("cell-bits", 11).with_text("coins", source.name);
                named.with_text("key", "groups")
            };
            for (x, row) in rows.iter().enumerate().filter(|_| repeats > 0) {
                runs[x].report(design, setting(row.signers), row.per_block);
            }
            // Where no seed failed, a run with no check and the same words signs on the keys that passed here.
            for (row, [of, passed]) in rows.iter().zip(tried).filter(|_| all) {
                let setting = setting(row.signers).with("of", of).with_text("sets", "all");
                Row::exact(design, &setting, "key-check-passes", passed, "count").print();
            }
        }
    }
}
