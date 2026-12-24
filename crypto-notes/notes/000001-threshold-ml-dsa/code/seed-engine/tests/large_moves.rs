//! Moves on residues modulo the large prime, most beside a twin with one rule left out.
mod common;

use common::{End, Moves, Play, Turn, batch, dealt, parties, terms};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::keys::Terms;
use seed_engine::lab::Data;
use seed_engine::large::{self, Six};
use seed_engine::program::{Family, Form, Parties, Place, Plan, Program, Ring, Wire};
use seed_engine::run::Run;
use seed_engine::{Abort, rule};

const SEEDS: Seeds = Seeds::Fixed("large moves");

/// a b + a and a star of c on d plus e are kept, and a b and e open.
struct Alone {
    plan: Plan,
    drawn: [Wire; 5],
    places: [Place; 4],
}

impl Alone {
    fn new(terms: &Terms, parties: Parties) -> Alone {
        let mut p = Program::new(terms, parties);
        let drawn = [500, 500, 512, 512, 200].map(|n| p.source(Family::All, Ring::Large, n));
        let [a, b, c, d, e] = drawn;
        let star = Form { products: Vec::new(), linear: Some(e), star: Some((c, d)) };
        let kept = [Form::product(a, b, Some(a)), star].map(|form| p.keep(form, parties.wide, 0));
        let (x, y) =
            (p.open(Form::product(a, b, None), parties.wide, 0), p.open(Form::linear(e), parties.narrow, 0));
        let plan = p.finish().unwrap();
        let places = [
            plan.place_of(kept[0]),
            plan.place_of(kept[1]),
            plan.place_of_public(x),
            plan.place_of_public(y),
        ];
        Alone { plan, drawn, places }
    }
}

impl Play for Alone {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, _: usize, _: &mut Run) -> Result<(), Abort> {
        Ok(())
    }
}

fn settings() -> [(Terms, Parties); 4] {
    let spare = |n, f, slots| (Terms { slots, ..terms(n, f) }, Parties { folds: false, ..parties(f, n, n) });
    [(terms(3, 1), parties(1, 3, 3)), (terms(6, 2), parties(2, 5, 6)), spare(4, 1, 1), spare(7, 2, 3)]
}

/// A run in which the low bit of the value that starts at this byte of a place flips toward all.
fn flipped(t: &Terms, play: &Alone, rules: u64, place: Place, byte: usize) -> End {
    let mut lie = |turn: Turn| {
        for v in (0..t.n).filter(|_| turn.step == play.plan.round(place)) {
            turn.replies[v][play.plan.reply_at(place, v).start + byte] ^= 1;
        }
    };
    let moves = Moves { rules, enter: &|_, _| {}, alter: None, lie: &mut lie };
    batch(&mut Meter::new(t.n), &dealt(t, SEEDS), play, SEEDS, 1, moves)
}

#[test]
fn a_false_value_fails_and_stands_without_its_row() {
    for (t, p) in settings() {
        let play = Alone::new(&t, p);
        for (i, byte) in (0..4).flat_map(|i| [(i, 0), (i, 49 * 12)]) {
            let without = if i < 2 { rule::KEPT_ROWS } else { rule::OPEN_ROWS };
            assert!(flipped(&t, &play, without, play.places[i], byte).ends.iter().all(|e| e.is_ok()));
            assert!(flipped(&t, &play, 0, play.places[i], byte).ends.iter().all(|e| *e == Err(Abort::Test)));
        }
    }
}

/// Two lanes of one place move by 5 and by -5, which cancel under equal weights.
#[test]
fn two_errors_cancel_without_weights() {
    for (t, p) in settings() {
        let play = Alone::new(&t, p);
        for (place, count) in play.places.into_iter().zip([500, 200, 500, 200]) {
            let end = |rules| {
                let mut lie = |turn: Turn| {
                    for v in (0..t.n).filter(|_| turn.step == play.plan.round(place)) {
                        let part = &mut turn.replies[v][play.plan.reply_at(place, v)];
                        let (mut x, mut bytes) = (large::take(part, count).unwrap(), Vec::new());
                        (x[3], x[9]) = (large::add(x[3], 5), large::sub(x[9], 5));
                        seed_engine::wire::put_wide(&mut bytes, &x, 49);
                        part.copy_from_slice(&bytes);
                    }
                };
                let moves = Moves { rules, enter: &|_, _| {}, alter: None, lie: &mut lie };
                batch(&mut Meter::new(t.n), &dealt(&t, SEEDS), &play, SEEDS, 5, moves).ends
            };
            assert!(end(0).iter().all(|e| *e == Err(Abort::Test)));
            assert!(end(rule::ROW_WEIGHTS).iter().all(|e| e.is_ok()));
        }
    }
}

#[test]
fn a_false_value_of_a_level_or_of_open_fails() {
    for (t, p) in &settings()[..2] {
        let play = Alone::new(t, *p);
        let (levels, _, last) = play.plan.levels(Ring::Large6);
        for (place, byte) in levels.iter().flat_map(|&l| [(l, 0), (l, 49)]).chain([(last.unwrap().1, 0)]) {
            assert!(flipped(t, &play, 0, place, byte).ends.iter().all(|e| *e == Err(Abort::Test)));
        }
    }
}

/// Holder 3 cheats. The sum toward it mends the replies to the others if all share its blind.
#[test]
fn a_cheater_reads_its_own_test() {
    let (t, p) = settings()[2];
    let play = Alone::new(&t, p);
    for without in [0, rule::BLINDS, rule::BLIND_TARGET] {
        let mut lie = |turn: Turn| {
            if turn.step == 1 {
                turn.replies.iter_mut().for_each(|r| r[0] ^= 1);
            }
            if turn.step == play.plan.rounds() + 1 {
                let own =
                    Six::decode(&turn.replies[3]).unwrap().plus(&Six::decode(turn.run(3).kept()).unwrap());
                for reply in turn.replies.iter_mut() {
                    let mended = Six::decode(reply).unwrap().minus(&own);
                    reply.clear();
                    mended.encode(reply);
                }
            }
        };
        let moves = Moves { rules: without, enter: &|_, _| {}, alter: None, lie: &mut lie };
        let end = batch(&mut Meter::new(4), &dealt(&t, SEEDS), &play, SEEDS, 2, moves);
        assert_eq!(end.passed(&[0, 1, 2]), if without == 0 { 0 } else { 3 });
    }
}

/// All left factors are zero, which Open shows if there is no last mask.
#[test]
fn the_last_mask_hides_the_left_factors() {
    let (t, p) = settings()[0];
    let play = Alone::new(&t, p);
    let zero = |_, run: &mut Run| {
        if run.done() == 0 {
            *run.points_mut(play.drawn[0]) = Data::Wide(vec![0; 500]);
            *run.points_mut(play.drawn[2]) = Data::Wide(vec![0; 512]);
        }
    };
    for without in [0, rule::LAST_MASK] {
        let mut x = Vec::new();
        let mut lie = |turn: Turn| {
            if turn.step == play.plan.rounds() {
                x = turn.replies[0].clone();
            }
        };
        let moves = Moves { rules: without, enter: &zero, alter: None, lie: &mut lie };
        let end = batch(&mut Meter::new(3), &dealt(&t, SEEDS), &play, SEEDS, 3, moves);
        assert!(end.passed(&[0, 1, 2]) == 3 && (x == [0; 37]) == (without != 0));
    }
}

#[test]
fn a_term_goes_under_the_pads_of_its_pairs() {
    let (t, p) = settings()[0];
    let (play, keys, mut seen) = (Alone::new(&t, p), dealt(&t, SEEDS), [0; 3]);
    let mut look = |turn: Turn| {
        if turn.step == 1 {
            let (run, place) = (turn.run(1), play.places[0]);
            let mut x = large::take(&turn.sent[1][play.plan.sent_at(place, 1)], 500).unwrap();
            let [a, b, mask] =
                [play.drawn[0], play.drawn[1], play.plan.parts_of(place).0.unwrap()].map(|w| run.wide(w));
            let form = |i: usize| large::sub(large::add(large::mul(a[i], b[i]), a[i]), mask[i]);
            for l in [1, 0, 2] {
                if l != 1 {
                    let mut s = keys[1].pair_stream(l, "seed-engine/pad", &[&[1, 0], &run.digest()]);
                    let off = if l > 1 { large::sub } else { large::add };
                    x.iter_mut().for_each(|x| *x = off(*x, large::draw(&mut s)));
                }
                seen[l] = (0..500).filter(|&i| x[i] == large::mul(form(i), large::lagrange(7, 1))).count();
            }
        }
    };
    let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut look };
    batch(&mut Meter::new(3), &keys, &play, SEEDS, 4, moves);
    assert_eq!(seen, [0, 0, 500]);
}
