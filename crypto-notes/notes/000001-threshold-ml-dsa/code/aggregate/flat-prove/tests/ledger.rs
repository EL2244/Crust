//! Each class of the registered form reaches its target, and misses it if one of four counts is one less.
#![cfg(not(feature = "gf128"))]
include!("kit/name.rs");

use flat_prove::ledger;
use flat_verify::pins::REGISTERED;
use flat_verify::pins::RegisteredPin;

/// The least bits a round must reach: 142 at category 1 and 203 at category 3.
const TARGET: f64 = if cfg!(feature = "gf192") { 142.0 } else { 203.0 };
/// Each kind of line in calc/aggregate/flat-rounds.out, with words that the ledger's names of that kind hold.
const KINDS: [(&str, &[&str]); 15] = [
    ("batching", &["alignment"]),
    ("ring switch", &["ring switch"]),
    ("folds", &["column round", "fold round"]),
    ("queries", &["boundary"]),
    ("outside sample", &["outside point"]),
    ("first sample", &["the sample's point"]),
    ("first draw", &["tf, rho"]),
    ("ring round", &["over F and F'"]),
    ("bases", &["eta and tau"]),
    ("trees and tables", &["the tree or the table", "the table's last round"]),
    ("Boolean half", &["Boolean half"]),
    ("weights of the key rows", &["phi"]),
    ("second sample", &["C2's sample point"]),
    ("key queries", &["queries to tree 0"]),
    ("sides, twist, tree of powers", &["sg", "lt", "twist", "second tree"]),
];
/// Holds the least line of each kind against the script's block for the form.
fn meets_the_script(form: &str, lines: Vec<(String, f64)>) {
    let out = include_str!("../../../calc/aggregate/flat-rounds.out");
    let block = out.lines().skip_while(|l| !l.starts_with(form)).skip(1);
    let mut count = 0;
    for line in block.take_while(|l| !l.contains("controls")) {
        let (kind, want) = line.trim().rsplit_once(' ').unwrap();
        let (want, words) = (want.parse::<f64>().unwrap(), KINDS.iter().find(|k| k.0 == kind).unwrap().1);
        let named = lines.iter().filter(|l| words.iter().any(|w| l.0.contains(w)));
        let least = named.map(|l| l.1).fold(f64::MAX, f64::min);
        // The script charges the last round of the whole form's table to all forms.
        let slack = if kind == "trees and tables" && !form.starts_with("whole") { 2.1 } else { 0.0 };
        assert!(want - 0.006 < least && least < want + 0.016 + slack, "{form}: {kind} {least}");
        count += 1
    }
    assert!(count >= 10, "{form}")
}
/// One line serves all rounds over F and F', some of which never grind.
const _: () = assert!(flat_verify::pins::GRIND_ROUNDS == 0);
#[test]
fn the_least_lines_are_the_computed_ones() {
    let form = if cfg!(feature = "gf192") { "registered, category 1" } else { "registered, category 3" };
    meets_the_script(form, REGISTERED.iter().flat_map(|p| ledger::registered_lines(p).1).collect());
    #[cfg(not(feature = "gf192"))]
    for (form, name) in [(flat_verify::Form::Whole, "whole"), (flat_verify::Form::Half, "half")] {
        let pins = flat_verify::pins::PINS.iter().filter(|p| p.form == form);
        meets_the_script(name, pins.flat_map(|p| ledger::lines(p).1).collect())
    }
}
/// A class also misses the target with one bit less at step 7 or 9, or one query less to tree 0 or to C1.
#[test]
fn each_class_of_the_registered_form_meets_the_target() {
    let less: [fn(&mut RegisteredPin); 4] = [
        |p| p.base.grind_roots -= 1,
        |p| p.grind_queries -= 1,
        |p| p.queries -= 1,
        |p| p.base.opening.queries -= 1,
    ];
    for pin in &REGISTERED {
        assert!(ledger::registered_weakest(pin) >= TARGET, "{pin:?}");
        for mut p in less.map(|c| (*pin, c)) {
            p.1(&mut p.0);
            assert!(ledger::registered_weakest(&p.0) < TARGET, "{:?}", p.0)
        }
    }
}
