//! Ties modulo p and in several slots. False moves fail under all rules, and most pass without one or two.
mod common;

use common::moves::{NOBODY, SEEDS, change, pair};
use common::ties::{Ties, spare};
use common::{Turn, dealt, honest, parties, terms};
use harness::Meter;
use seed_engine::keys::Terms;
use seed_engine::lab::Data;
use seed_engine::program::{Factors, Family, Parties, Program, Ring, SHORT_SUMS};
use seed_engine::run::Run;
use seed_engine::{Abort, fp, fq, rule};

fn settings() -> [(Terms, Parties); 4] {
    [(terms(3, 1), parties(1, 3, 3)), (terms(5, 2), parties(2, 5, 5)), spare(1), spare(2)]
}

fn silent<'a>() -> Box<dyn FnMut(Turn) + 'a> {
    Box::new(|_| {})
}

#[test]
fn true_ties_pass() {
    for (among, lanes) in settings().into_iter().zip([1, 700, 30, 64]) {
        let p = Ties::new(among, lanes);
        assert!(honest(&mut Meter::new(p.terms.n), &dealt(&p.terms, SEEDS), &p, SEEDS, 0).is_ok());
    }
}

#[test]
fn false_bits_in_each_part() {
    for among in settings() {
        let p = Ties::new(among, 5);
        for (i, rule) in [(0, rule::LINK_SUMS), (1, rule::SHORT_SUMS)] {
            let ends = p.dealt[i].sides.iter().scan(0, |end, &w| {
                *end += p.plan.count(w);
                Some(*end - 1)
            });
            for at in ends {
                let enter = |me, run: &mut Run| {
                    if me == p.dealt[i].owner && run.done() == 0 {
                        p.enter(i, run, at, 2);
                    }
                };
                pair(&p.terms, &p, rule, 1, &enter, None, &silent);
            }
        }
    }
}

/// A number that is p too large is a second name of its residue.
#[test]
fn a_second_name_passes_and_its_neighbour_fails() {
    let p = Ties::new(spare(1), 4000);
    let moved = |by: u32| {
        let enter = |me, run: &mut Run| {
            if me == p.dealt[1].owner && run.done() == 0 {
                let at = run.known_residues(p.dealt[1].sides[0]).iter().position(|&x| x < 2).unwrap();
                p.enter(1, run, at, by);
            }
        };
        let moves = common::Moves { rules: 0, enter: &enter, alter: None, lie: &mut |_| {} };
        common::moves::play(&p.terms, &p, 0, moves).passed(&[0, 1, 2])
    };
    assert_eq!([moved(fp::MOD), moved(fp::MOD + 1)], [3, 0]);
}

#[test]
fn notes_modulo_p_that_fit_false_bits() {
    let p = Ties::new((terms(5, 2), parties(2, 5, 5)), 9);
    let note = p.plan.dealers().last().unwrap().short.2;
    let enter = |me, run: &mut Run| {
        if me == 4 && run.done() == 0 {
            let x = run.known_residues(p.dealt[1].sides[0])[3];
            p.enter(1, run, 3, 1024 + 7 - x);
        }
    };
    let alter = |me, run: &mut Run| {
        if me == 4 && run.done() + 1 == p.plan.round(note) {
            let gap = fp::sub(7, run.known_residues(p.dealt[1].sides[0])[3]);
            let moves: Vec<_> = run.weights(p.dealt[1].tie).iter().map(|w| fp::mul(gap, w[3])).collect();
            let Data::Residues(e) = run.handed_mut(note) else { panic!("a note") };
            (0..SHORT_SUMS).for_each(|t| e[t] = fp::sub(e[t], moves[t]));
        }
    };
    pair(&p.terms, &p, rule::TREE_PRODUCTS, 1, &enter, Some(&alter), &silent);
}

#[test]
fn a_false_note_modulo_p() {
    let p = Ties::new((terms(3, 1), parties(1, 3, 3)), 9);
    let note = p.plan.dealers().last().unwrap().short.2;
    let both = rule::SHORT_SUMS | rule::TREE_PRODUCTS;
    let alter = |me, run: &mut Run| {
        if let (2, Data::Residues(e)) = (me, run.handed_mut(note)) {
            e[19] = fp::add(e[19], 1);
        }
    };
    pair(&p.terms, &p, both, 1, &NOBODY, Some(&alter), &silent);
    let over = common::Moves {
        rules: 0,
        enter: &NOBODY,
        alter: None,
        lie: &mut change(&p, note, None, |b| b.fill(255)),
    };
    assert_eq!(common::moves::play(&p.terms, &p, 0, over).ends[0], Err(Abort::Malformed));
}

/// If the parts of the gap were all read at slot 0, true ties would fail.
#[test]
fn the_gap_has_a_part_in_each_slot() {
    let p = Ties::new(spare(2), 5);
    for (rules, passed) in [(0, 7), (rule::TIE_SLOTS, 0)] {
        let moves = common::Moves { rules, enter: &NOBODY, alter: None, lie: &mut |_| {} };
        assert_eq!(common::moves::play(&p.terms, &p, 0, moves).passed(&[0, 1, 2, 3, 4, 5, 6]), passed);
    }
}

#[test]
fn programs_that_break_a_rule() {
    let (t, among) = (terms(3, 1), parties(1, 3, 3));
    let build = |rings: [Ring; 2], weight: u32, factor: u32, more: bool| {
        let mut p = Program::new(&t, among);
        let sides = rings.map(|ring| p.source(Family::All, ring, 4));
        let (bit, tie) = (p.source(Family::Known(0, 0), Ring::Bit, 8), p.tie_parts(&sides));
        p.numbers(0, &[(bit, weight)], Factors::Direct(tie, factor));
        if more {
            let other = p.source(Family::All, Ring::Residue, 4);
            p.tie(other);
        }
        p.finish().is_ok()
    };
    let (short, long) = ([Ring::Short; 2], [Ring::Residue; 2]);
    assert!(build(short, 1023, 1020, false) && build(long, 1024, fq::inverse(3), true));
    assert!(!build(short, 1024, 1, false) && !build(short, 1, 1021, false) && !build(short, 1, 1, true));
    assert!(!build([Ring::Short, Ring::Residue], 1, 1, false) && !build([Ring::K; 2], 1, 1, false));
    // Each modulus has both ties and numbers, or neither.
    let both = |ties: [bool; 2], numbers: [bool; 2], empty: bool| {
        let mut p = Program::new(&t, among);
        let bit = p.source(Family::Known(0, 0), Ring::Bit, 4);
        let sides = [Ring::Residue, Ring::Short].map(|ring| p.source(Family::All, ring, 4));
        let made = [0, 1].map(|i| ties[i].then(|| p.tie_parts(&sides[i..i + 1])));
        if numbers[0] {
            let factors = p.factors(4, 0);
            p.numbers(0, &[(bit, 1)], factors);
        }
        if let (Some(tie), true) = (made[1], numbers[1]) {
            p.numbers(0, &[(bit, 1)], Factors::Direct(tie, 1));
        }
        if empty {
            p.tie_parts(&[]);
        }
        p.finish().is_ok()
    };
    assert!(both([true; 2], [true; 2], false) && !both([true; 2], [true; 2], true));
    assert!(!both([false, true], [true; 2], false) && !both([true; 2], [true, false], false));
}
