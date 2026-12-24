//! With no feature, the forms on seeds make keys and pools and sign, with the bytes of the vectors. Work ahead changes no
//! byte.
#[allow(dead_code)]
mod common;
use common::{generated, meets, stored};
use glaze_helped::Layout;
use glaze_helped::ahead::Shape;
use glaze_helped::rows::Kind::{Ramp, Teams, Triangle};
use glaze_helped::rows::{self, Plan};
use harness::Meter;
use harness::seed::Seeds;

/// The lists of numbers in a line of inputs.
fn lists(name: &str, what: &str) -> Vec<Vec<usize>> {
    let text = stored("steps", &format!("input {name}, {what}"));
    let list =
        |part: &str| part.split(|c: char| !c.is_ascii_digit()).filter_map(|x| x.parse().ok()).collect();
    text.split(']').map(list).filter(|x: &Vec<usize>| !x.is_empty()).collect()
}

fn masks(lists: Vec<Vec<usize>>) -> Vec<u64> {
    lists.iter().map(|list| list.iter().map(|i| 1 << i).sum()).collect()
}

#[test]
fn helpers_online_meet_the_vectors() {
    let keys = [
        ("ramp 5 3", Ramp, false, 5, 3),
        ("ramp 9 5", Ramp, false, 9, 5),
        ("ramp 9 9", Ramp, false, 9, 9),
        ("triangle 7 4", Triangle, false, 7, 4),
        ("stock 5 3", Triangle, true, 5, 3),
        ("teams 25 6", Teams, false, 25, 6),
        ("closed 25 6", Teams, false, 25, 6),
    ];
    for (at, (name, kind, stock, n, active)) in keys.into_iter().enumerate() {
        let row = rows::find(kind, stock, n, active).expect("a row");
        let plan = Plan::new(&row, row.base.f + 1, &masks(lists(name, "lists"))).expect("a plan");
        let plan = if name.starts_with("closed") { plan.close().expect("a plan") } else { plan };
        let (mut meter, seeds) = (Meter::new(n).with_transcript(), Seeds::Fixed("vectors"));
        let made = generated(&mut meter, &plan, seeds);
        let key = vec![
            ("transcript of key generation", meter.transcript().to_vec()),
            ("kid", made.filed[0].to_vec()),
        ];
        meets("runs", name, key, 2);
        let sets = ["signer set", "named set", "approvers"].map(|what| lists(name, what).concat());
        let (sets, layout) = (sets.each_ref().map(|x| &x[..]), Layout { blocks: 10, attempts: 6 });
        let lines = common::online(&mut meter, &made, sets, layout, (seeds, at % 2 == 1));
        meets("runs", name, lines.expect("a signature"), 11);
    }
}

#[test]
fn helpers_ahead_meet_the_vectors() {
    let keys: [(_, _, _, _, &[u64], &[usize]); 2] = [
        ("ramp", Ramp, false, 5, &[], &[1, 2, 3]),
        ("stock", Triangle, true, 7, &[0b11, 0b1100, 0b111_0000], &[1, 3, 4, 6]),
    ];
    for ((name, kind, stock, n, lists, signers), ahead) in keys.into_iter().zip([false, true]) {
        let fits = |r: &rows::Row| (r.kind, r.stock, r.base.n) == (kind, stock, n);
        let plan =
            Plan::ahead(&rows::ahead().into_iter().find(fits).expect("a row"), 3, lists).expect("a plan");
        let (mut meter, seeds) = (Meter::new(n).with_transcript(), Seeds::Fixed("ahead"));
        let (made, set) = (generated(&mut meter, &plan, seeds), Vec::from_iter(0..n));
        meets("ahead", name, vec![("kid", made.filed[0].to_vec())], 1);
        for (form, coin) in [("plain", false), ("coin", true)] {
            let shape = Shape { coin, series: 3, blocks: 2, attempts: n };
            let lines = common::ahead(&mut meter, &made, [&set, signers], shape, (seeds, ahead));
            meets("ahead", &format!("{name}, {form}"), lines.expect("a signature"), 7);
        }
    }
}
