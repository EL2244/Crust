//! Residues modulo p, places in any slot, wires in further slots, forms in parts and picks.
mod common;

use common::moves::{NOBODY, SEEDS, change, pair, play};
use common::short::Short;
use common::{Moves, Turn, dealt, honest, parties, terms};
use harness::Meter;
use seed_engine::keys::{Long, Terms};
use seed_engine::program::{Dot, Factors, Family, Form, Parties, Place, Program, Ring, View};
use seed_engine::{Abort, fp, rule, wire};

fn spare(f: usize) -> (Terms, Parties) {
    let n = 3 * f + 1;
    (Terms { slots: f + 1, ..terms(n, f) }, Parties { wide: (1 << n) - 1, folds: false, ..parties(f, n, n) })
}

fn both() -> [Short; 2] {
    [(terms(5, 2), parties(2, 5, 5)), spare(2)].map(|(t, p)| Short::new(&t, p, 70).unwrap())
}

/// Adds one modulo p to the first residue of a place in Short and P26, and else flips the place's first bit.
fn shift(p: &Short, place: Place, ring: Ring) -> impl FnMut(Turn) {
    change(p, place, None, move |b| match ring {
        Ring::Short | Ring::P26 => {
            let x = fp::add(b[0] as u32 | (b[1] as u32 & 3) << 8, 1);
            (b[0], b[1]) = (x as u8, b[1] & !3 | (x >> 8) as u8);
        }
        _ => b[0] ^= 1,
    })
}

#[test]
fn honest_batches_give_true_values() {
    let flat = Parties { folds: false, ..parties(1, 4, 4) };
    let keccak = Terms { long: Long::Keccak, ..terms(3, 1) };
    let plain =
        [(3, 1), (5, 2), (7, 3), (16, 1)].map(|(n, f)| (terms(n, f), parties(f, 2 * f + 1, 2 * f + 1)));
    for (t, parties) in plain
        .into_iter()
        .chain([(terms(4, 1), flat), (keccak, parties(1, 3, 3))])
        .chain([1, 2, 3, 4].map(spare))
    {
        for lanes in [1, 64, 3001] {
            let p = Short::new(&t, parties, lanes).unwrap();
            let end = honest(&mut Meter::new(t.n), &dealt(&t, SEEDS), &p, SEEDS, 0).unwrap();
            assert_eq!(p.wrong(&end), (0, 0));
        }
    }
}

#[test]
fn a_bundle_carries_the_values_of_all_slots() {
    let ([plain, _], (t, parties)) = (both(), spare(2));
    let whole = Ring::P26.bytes(9);
    assert_eq!(plain.plan.sent(1, 0), whole + 9 + wire::bytes(70, 23) + wire::bytes(70, 10));
    let p = Short::new(&t, parties, 960).unwrap();
    assert_eq!(p.plan.sent(1, 0), whole + 120 * 34);
    assert_eq!(p.plan.replied(1, 0), whole + 3 * 120 * 34);
}

#[test]
fn false_replies_at_each_place() {
    for p in both() {
        for cell in p.cells.iter().flatten() {
            let lie = || shift(&p, p.plan.place_of(cell.z[0]), cell.ring);
            assert!(
                p.wrong(&pair(&p.terms, &p, rule::KEPT_ROWS, 1, &NOBODY, None, &|| Box::new(lie()))).0 > 0
            );
            for public in [cell.product, cell.shown] {
                let lie = || shift(&p, p.plan.place_of_public(public), cell.ring);
                let end = pair(&p.terms, &p, rule::OPEN_ROWS, 1, &NOBODY, None, &|| Box::new(lie()));
                assert_eq!(p.wrong(&end), (0, 1));
            }
        }
        for (cell, public) in p.cells[0].iter().zip(p.parts) {
            let lie = || shift(&p, p.plan.place_of_public(public), cell.ring);
            let end = pair(&p.terms, &p, rule::OPEN_ROWS, 1, &NOBODY, None, &|| Box::new(lie()));
            assert_eq!(p.wrong(&end), (0, 1));
        }
        for (w, ring) in p.picked.iter().map(|x| (x.kept, Ring::Bit)).chain([(p.whole[2], Ring::P26)]) {
            let lie = || shift(&p, p.plan.place_of(w), ring);
            let end = pair(&p.terms, &p, rule::KEPT_ROWS, 1, &NOBODY, None, &|| Box::new(lie()));
            assert_eq!(p.wrong(&end), (1, 0));
        }
    }
}

/// An error of 1 in one group and of -1 in the next cancel if the groups share a weight.
#[test]
fn errors_in_two_groups_cancel() {
    for p in both() {
        let cell = &p.cells[p.cells.len() - 1][2];
        let lie = || {
            change(&p, p.plan.place_of_public(cell.product), None, |b| {
                let (mut values, mut out) = (fp::take(b, 70).unwrap(), Vec::new());
                (values[3], values[29]) = (fp::add(values[3], 1), fp::sub(values[29], 1));
                wire::put_values(&mut out, &values, 10);
                b.copy_from_slice(&out);
            })
        };
        let end = pair(&p.terms, &p, rule::ROW_WEIGHTS, 1, &NOBODY, None, &|| Box::new(lie()));
        assert_eq!(p.wrong(&end), (0, 2));
    }
}

#[test]
fn the_check_modulo_p_refuses_false_and_malformed_values() {
    let [p, packed] = both();
    let ends = |p: &Short, lie: &mut dyn FnMut(Turn)| {
        play(&p.terms, p, 0, Moves { rules: 0, enter: &NOBODY, alter: None, lie }).ends
    };
    let (levels, _, last) = p.plan.levels(Ring::P26);
    for place in levels.into_iter().chain(last.map(|x| x.1)) {
        assert!(ends(&p, &mut shift(&p, place, Ring::P26)).iter().all(|e| *e == Err(Abort::Test)));
        let mut over = change(&p, place, Some(0), |b| (b[0], b[1]) = (253, b[1] | 3));
        assert_eq!(ends(&p, &mut over)[0], Err(Abort::Malformed));
    }
    for p in [&p, &packed] {
        // The part modulo p fills the last 33 bytes of the reply to Verdict.
        let at = |by: fn(&mut [u8])| {
            move |turn: Turn| {
                if turn.step == p.plan.rounds() + 1 {
                    assert_eq!(turn.replies[0].len(), 97);
                    by(&mut turn.replies[0][64..]);
                }
            }
        };
        assert!(ends(p, &mut at(|_| {})).iter().all(Result::is_ok));
        assert_eq!(ends(p, &mut at(|b| b[0] = if b[0] > 0 { b[0] - 1 } else { 1 }))[0], Err(Abort::Test));
        assert_eq!(ends(p, &mut at(|b| b[32] |= 16))[0], Err(Abort::Malformed));
        assert_eq!(ends(p, &mut at(|b| (b[0], b[1]) = (253, b[1] | 3)))[0], Err(Abort::Malformed));
        let place = p.plan.place_of(p.cells[0][2].z[0]);
        let mut over = change(p, place, Some(0), |b| (b[0], b[1]) = (253, b[1] | 3));
        assert_eq!(ends(p, &mut over)[0], Err(Abort::Malformed));
    }
}

/// Among seven on two slots the bare points have degree five, so their sixth difference shows whether covers are on.
#[test]
fn covers_hide_the_points_of_a_bundle() {
    let (t, parties) = (Terms { slots: 2, ..spare(2).0 }, spare(2).1);
    let p = Short::new(&t, parties, 8).unwrap();
    let bare = |rules| {
        let mut sent = Vec::new();
        let mut lie = |turn: Turn| sent.push(turn.sent.to_vec());
        assert_eq!(
            play(&t, &p, 0, Moves { rules, enter: &NOBODY, alter: None, lie: &mut lie }).passed(&[0]),
            1
        );
        let signs = [1, -6, 15, -20, 15, -6, 1i64];
        let zero = |from: usize, bits: usize, modulus: i64| {
            let values = |j: usize| wire::take_values(&sent[1][j][from..from + bits], 8, bits).unwrap();
            (0..8).all(|l| (0..7).map(|j| signs[j] * values(j)[l] as i64).sum::<i64>() % modulus == 0)
        };
        [zero(4, 23, mldsa::Q as i64), zero(27, 10, fp::MOD as i64)]
    };
    assert_eq!((bare(0), bare(rule::COVERS)), ([false; 2], [true; 2]));
}

#[test]
fn programs_that_break_a_rule() {
    let (t, parties) = spare(2);
    let build = |follow: bool, step: usize, good: bool| {
        let mut p = Program::new(&t, parties);
        if follow {
            p.follow();
        }
        let rings = [Ring::Bit, Ring::Short, Ring::P26];
        let [x, a, v] = rings.map(|ring| p.source(Family::All, ring, 8));
        p.turn_to(1);
        let [y, b, w] = rings.map(|ring| p.source(Family::All, ring, 8));
        let pick = |yes, no| if good { yes } else { no };
        match step {
            0 => _ = p.keep_in(Form::product(b, b, None), 127, 0, pick(0b101, 0b011)),
            1 => _ = p.keep_in(Form::product(y, y, None), 127, 0, pick(0b100, 0b1000)),
            2 => _ = p.keep(Form::product(b, if good { b } else { a }, None), 127, 0),
            3 => _ = p.open_parts(&[a, if good { b } else { a }], 7, 0),
            4 => _ = p.open_parts(&[a, if good { b } else { y }], 7, 0),
            5 => _ = p.open_parts(&[a, b], pick(7, 3), 0),
            6 => _ = p.open_parts(&[a, b][..pick(2, 0) as usize], 7, 0),
            7 => _ = p.input(0, if good { Ring::Bit } else { Ring::Short }, 8, 1),
            8 => {
                let by = p.picks(3, 0);
                p.pick(&[y, if good { y } else { x }], by);
            }
            9 => {
                let by = p.picks(3, 0);
                p.pick(&[y, if good { y } else { b }], by);
            }
            10 => {
                p.turn_to(pick(0, 1) as usize);
                let whole = if good { v } else { w };
                p.keep(Form::product(whole, whole, None), 127, 0);
            }
            11 => {
                p.turn_to(0);
                p.keep_in(Form::product(v, v, None), 127, 0, pick(0, 2));
            }
            12 => {
                let c = p.source(Family::All, Ring::Short, pick(8, 9) as usize);
                p.open_parts(&[a, c], 7, 0);
            }
            13 => _ = p.open_parts(&[if good { a } else { v }], 7, 0),
            14 => _ = p.open(Form::linear(b), 7, 0),
            15 => _ = p.open_parts(&[a, b], 7, 0),
            _ => {
                p.pack(false);
                p.keep(Form::product(y, y, None), 127, 0);
            }
        }
        p.pack(true);
        p.turn_to(1);
        p.keep(Form::product(y, y, None), 127, 0);
        p.finish().is_ok()
    };
    assert!((0..14).all(|step| build(true, step, true) && !build(true, step, false)));
    assert!((14..17).all(|step| build(true, step, true) && !build(false, step, true)));
}

/// A program among four with call number 1 to 11 of sections 10 and 11, or with none. Number 8 is a run. A loose place
/// over this ring may come first.
fn with_call(t: &Terms, call: usize, first: Option<Ring>) -> Program {
    let view = |wire| View { wire, start: 0, row: 0, step: 1 };
    let among = Parties { preparers: 15, outsiders: 0, wide: 15, narrow: 3, folds: false };
    let mut p = if call == 8 { Program::run(t, 15, true, false) } else { Program::new(t, among) };
    let (b, r) = (p.given(Ring::Bit, 8, 0, 0), p.given(Ring::Residue, 8, 0, 0));
    if let Some(ring) = first {
        p.loose(ring, 1, 0, 15, 1);
    }
    p.open(Form::linear(b), 15, 0);
    match call {
        0 | 8 => {}
        1 => p.follow(),
        2 => _ = p.given(Ring::Short, 8, 0, 0),
        3 => _ = p.zeros(8),
        4 => {
            let by = p.picks(3, 0);
            p.pick(&[b], by);
        }
        5 => {
            _ = p.keep_dot(Dot { left: view(b), right: view(b), outer: 1, rows: 1, cols: 1, inner: 8 }, 15, 0)
        }
        6 => _ = p.keep_in(Form::product(b, b, None), 15, 0, 2),
        7 => {
            let (tie, x) = (p.tie_parts(&[r, r]), p.input(0, Ring::Bit, 16, 1));
            p.numbers(0, &[(x, 1)], Factors::Direct(tie, 1));
        }
        9 => {
            let x = p.input(0, Ring::Bit, 4, 1);
            p.turn_to(1);
            let side = p.paired(4).1;
            let tie = p.tie_parts(&[side]);
            p.numbers(0, &[(x, 1)], Factors::Direct(tie, 1));
        }
        10 => _ = p.given(Ring::P26, 1, 0, 0),
        _ => {
            p.follow();
            p.turn_to(1);
            let x = p.given(Ring::Bit, 8, 0, 0);
            p.open_parts(&[b, x], 15, 0);
        }
    }
    p
}

/// On slots a loose place goes with none of these calls. On one slot it goes with all that one slot admits.
#[test]
fn loose_places_stay_apart_on_slots() {
    for (slots, ring) in [(2, Ring::K), (2, Ring::F), (1, Ring::K)] {
        for call in (0..12).filter(|c| *c != 8 && (slots == 2 || ![6, 9, 11].contains(c))) {
            let t = Terms { slots, ..terms(4, 1) };
            let mut last = with_call(&t, call, None);
            last.turn_to(0);
            last.loose(ring, 1, 0, 15, 1);
            let ends = [with_call(&t, call, Some(ring)), last].map(|p| p.finish().is_ok());
            assert_eq!(ends, [call == 0 || slots == 1; 2], "{slots} {call}");
        }
    }
}

/// The same beside a list of picks that nothing reads, and beside a place that all send outside a bundle.
#[test]
fn loose_places_stay_apart_from_other_layouts() {
    for (slots, call) in [1, 2].into_iter().flat_map(|s| (0..7).map(move |c| (s, c))) {
        let passes = |loose: bool| {
            let mut p = with_call(&Terms { slots, ..terms(4, 1) }, 0, loose.then_some(Ring::K));
            let (b, r) = (p.given(Ring::Bit, 8, 0, 0), p.given(Ring::Residue, 8, 0, 0));
            p.pack((3..6).contains(&call));
            match call {
                0 => _ = p.keep(Form::product(b, b, None), 15, 0),
                1 => _ = p.open(Form::linear(r), 15, 0),
                2 => _ = (p.keep(Form::product(r, r, None), 15, 0), p.open(Form::linear(b), 7, 0)),
                3 => _ = p.picks(3, 0),
                4 => _ = p.open_parts(&[b], 15, 0),
                5 => _ = p.open_parts(&[b], 7, 0),
                _ => {
                    let z = p.given(Ring::Z(13), 8, 0, 0);
                    p.open(Form::linear(z), 15, 0);
                }
            }
            p.finish().is_ok()
        };
        assert_eq!(
            [passes(false), passes(true)],
            [true, slots == 1 || [2, 5].contains(&call)],
            "{slots} {call}"
        );
    }
}

#[test]
fn values_modulo_powers_of_two_stay_apart() {
    let t = Terms { slots: 2, ..terms(4, 1) };
    for (call, ring) in (0..12).flat_map(|c| [None, Some(Ring::Z(13)), Some(Ring::P)].map(|r| (c, r))) {
        let mut p = with_call(&t, call, None);
        if let Some(ring) = ring {
            p.given(ring, 8, 0, 0);
        }
        let good = if call == 8 { p.grow().is_ok() } else { p.finish().is_ok() };
        assert_eq!(good, call == 0 || ring.is_none(), "{call} {ring:?}");
    }
    for ring in [Ring::Residue, Ring::Z(13), Ring::P] {
        let among = Parties { preparers: 15, outsiders: 0, wide: 15, narrow: 3, folds: false };
        let mut p = Program::new(&t, among);
        let x = p.source(Family::All, ring, 8);
        p.open_parts(&[x], 15, 0);
        assert_eq!(p.finish().is_ok(), ring == Ring::Residue);
    }
}

/// Over 64 held sets share a weight.
#[test]
fn sums_of_many_sets_stay_in_their_words() {
    let t = terms(17, 8);
    let p = Short::new(&t, parties(8, 17, 17), 300).unwrap();
    let end = honest(&mut Meter::new(17), &dealt(&t, SEEDS), &p, SEEDS, 0).unwrap();
    assert_eq!(p.wrong(&end), (0, 0));
}
