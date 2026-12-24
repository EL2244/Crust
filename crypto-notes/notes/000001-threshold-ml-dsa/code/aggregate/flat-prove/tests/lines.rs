//! Tests that the lines of round errors at category 3 meet their formulas and the target of 203 bits.
#![cfg(not(any(feature = "gf128", feature = "gf192")))]
include!("kit/name.rs");

use engine::boolean::opening::errors::code_at;
use flat_prove::ledger;
use flat_verify::fp;
use flat_verify::fq;
use flat_verify::pins::PINS;
use flat_verify::pins::Pin;
use flat_verify::pins::REGISTERED;
use flat_verify::pins::RegisteredPin;

const CLOSE: f64 = 1e-12;
/// The bits of a round whose error is `charge` over 2^256.
fn over_e(charge: f64) -> f64 {
    256.0 - charge.log2()
}
/// The largest chance of one value of ChalF and of ChalF'.
fn top_chances() -> (f64, f64) {
    let one = |m: u128, bits: u32| (1u128 << bits).div_ceil(m) as f64 / 2f64.powi(bits as i32);
    (one(fq::Q.into(), 46).powi(9), one(fp::P.into(), 64).powi(5))
}
/// The list size, the count of bad fold challenges and the agreement of a code.
fn group(rows: usize, rate: usize) -> (f64, f64, f64) {
    let c = code_at(rows, rate, 64);
    (c.list, c.log_exc.exp2(), c.alpha)
}
fn line(lines: &[(String, f64)], name: &str) -> f64 {
    lines.iter().find(|l| l.0 == name).expect(name).1
}
fn meets(lines: &[(String, f64)], want: &[(&str, f64)]) {
    for (name, bits) in want {
        let got = line(lines, name);
        assert!((got - bits).abs() < CLOSE, "{name}: {got} for {bits}")
    }
}
/// The expected lines on the slot oracle (C1) of a class.
fn on_c1(pin: &Pin) -> [(&'static str, f64); 5] {
    let (list, exceptional, _) = group(pin.log_rows(), pin.opening.log_inv_rate);
    let variables = (pin.n + pin.form.log_words() + 6) as f64;
    [
        ("the sample's point", over_e(list * (list - 1.0) / 2.0 * variables)),
        ("a round of the tree or the table, the last with u", over_e(4.0 * list)),
        ("batching and alignment", over_e(2.0 * list)),
        ("ring switch", over_e(3.0 * 2f64.powi(31) * list)),
        ("a column round", over_e(exceptional + 2.0 * list)),
    ]
}
/// The expected bits of the queries to tree 0 with ga and ga'.
fn tree_queries(pin: &RegisteredPin) -> f64 {
    let (eps_f, eps_p) = top_chances();
    let agree = ((64u128 << pin.base.n) - 1) * (1u128 << 51).div_ceil(1023);
    let agree = agree as f64 / 2f64.powi(64);
    let degree = (pin.queries + 1) as f64;
    let error = agree.powi(pin.queries as i32) + degree * eps_f + degree * eps_p;
    f64::from(pin.grind_queries) - error.log2()
}
/// The expected bits of the queries at boundary 0 of the opening.
fn first_boundary(pin: &RegisteredPin, lines: &[(String, f64)]) -> f64 {
    let (s, f) = (&pin.base.opening, &pin.folds);
    let first = group(pin.base.log_rows(), s.log_inv_rate).2;
    let second = group(f.log_rows, f.log_inv_rate).2;
    let passes = first.powi(s.queries as i32).max(second.powi(f.queries as i32));
    let square = 256.0 - line(lines, "level 0: outside point") - pin.base.log_rows() as f64;
    let list = (square / 2.0).exp2().round();
    let batching = list * (s.queries + f.queries + 1) as f64 / 2f64.powi(256);
    f64::from(s.grinding[0]) - (passes + batching).log2()
}
#[test]
fn the_lines_on_the_slot_oracle_meet_their_formulas() {
    for pin in PINS.iter() {
        meets(&ledger::lines(pin).1, &on_c1(pin))
    }
}
#[test]
fn the_registered_lines_meet_their_formulas() {
    for pin in REGISTERED.iter() {
        let (lists, lines) = ledger::registered_lines(pin);
        let (l0, exc_0, _) = group(pin.base.log_rows(), pin.base.opening.log_inv_rate);
        let (l1, exc_1, _) = group(pin.folds.log_rows, pin.folds.log_inv_rate);
        assert_eq!(lists.map(f64::round), [l0, l1]);
        meets(&lines, &on_c1(&pin.base));
        let variables = (pin.base.n + 9) as f64;
        meets(
            &lines,
            &[
                ("phi", -top_chances().0.log2()),
                ("C2's sample point", over_e(l1 * (l1 - 1.0) / 2.0 * variables)),
                ("the queries to tree 0, ga and ga'", tree_queries(pin)),
                ("a round of the Boolean half, z with ub and lambda with u", over_e(127.0 * l0)),
                ("C1's last column round, with C2's batching", over_e(exc_0 + 2.0 * l0 + 2.0 * l1)),
                ("C2's alignment", over_e(2.0 * l1)),
                ("C2's ring switch", over_e(3.0 * 2f64.powi(31) * l1)),
                ("C2's last column round, with the join", over_e(exc_1 + 2.0 * l1 + l0 * l1)),
                ("boundary 0: queries", first_boundary(pin, &lines)),
            ],
        )
    }
}
/// At larger counts of queries the formulas still hold and give over one bit more than the pinned sets.
#[test]
fn the_small_terms_lead_at_many_queries() {
    for (tree, first, second) in [(19, 70, 60), (40, 200, 150), (60, 90, 300)] {
        let mut pin = REGISTERED[0];
        (pin.queries, pin.base.opening.queries, pin.folds.queries) = (tree, first, second);
        let lines = ledger::registered_lines(&pin).1;
        let want = [
            ("the queries to tree 0, ga and ga'", tree_queries(&pin)),
            ("boundary 0: queries", first_boundary(&pin, &lines)),
        ];
        meets(&lines, &want);
        let pinned = ledger::registered_lines(&REGISTERED[0]).1;
        assert!(want.iter().all(|w| w.1 > line(&pinned, w.0) + 1.0))
    }
}
/// Each class reaches 203 bits, and falls short with one bit less at step 2 or 6, or one query less to C1.
#[test]
fn each_class_meets_the_target() {
    let meets = |p: &Pin| ledger::weakest(p) >= 203.0;
    for p in &PINS {
        assert!(meets(p), "class {}: {:?}", p.byte, ledger::lines(p));
        assert!(!meets(&Pin { grind_first: p.grind_first - 1, ..*p }));
        assert!(!meets(&Pin { grind_roots: p.grind_roots - 1, ..*p }));
        let mut fewer = *p;
        fewer.opening.queries -= 1;
        assert!(!meets(&fewer))
    }
}
