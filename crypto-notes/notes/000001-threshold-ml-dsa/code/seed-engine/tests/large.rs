//! Batches on residues modulo the large prime, with a check ring of 22 bits and a long star beside them.
mod common;

use common::large::Large;
use common::{Moves, Turn, batch, dealt, honest, parties, terms};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::keys::Terms;
use seed_engine::program::{Family, Form, Parties, Program, Ring, Wire};

const SEEDS: Seeds = Seeds::Fixed("large");

fn settings() -> Vec<(Terms, Parties)> {
    let spare = |n, f, slots| (Terms { slots, ..terms(n, f) }, Parties { folds: false, ..parties(f, n, n) });
    vec![
        spare(4, 1, 1),
        spare(4, 1, 2),
        spare(7, 2, 3),
        (terms(3, 1), parties(1, 3, 3)),
        (terms(6, 2), parties(2, 5, 6)),
    ]
}

#[test]
fn honest_batches_give_true_values() {
    for (i, (t, p)) in settings().into_iter().enumerate() {
        let (keys, play) = (dealt(&t, SEEDS), Large::new(&t, p));
        play.check(&honest(&mut Meter::new(t.n), &keys, &play, SEEDS, i as u64).unwrap());
    }
}

/// One bit of a reply is flipped toward all, at places over all rounds.
#[test]
fn no_false_reply_passes() {
    for (t, p) in settings().into_iter().filter(|s| s.0.n < 5) {
        let (keys, play) = (dealt(&t, SEEDS), Large::new(&t, p));
        for (round, part) in (1..=play.plan.rounds()).flat_map(|r| [(r, 1), (r, 4), (r, 7)]) {
            let mut lie = |turn: Turn| {
                for reply in turn.replies.iter_mut().filter(|_| turn.step == round) {
                    let at = reply.len() * part / 8;
                    reply[at] ^= 1;
                }
            };
            let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
            let end = batch(&mut Meter::new(t.n), &keys, &play, SEEDS, 9, moves);
            assert!(end.ends.iter().all(|e| e.is_err()));
        }
    }
}

#[test]
fn programs_outside_the_rules_are_refused() {
    let (t, p) = settings().remove(1);
    let refused = |make: &dyn Fn(&mut Program, Wire)| {
        let mut program = Program::new(&t, p);
        let a = program.source(Family::All, Ring::Large, 256);
        program.keep(Form::product(a, a, None), p.wide, 0);
        make(&mut program, a);
        program.finish().is_err()
    };
    let star = |x: &mut Program, a, count, panel| {
        let zero = x.given(Ring::Large, count, 0, 0);
        x.keep(Form { products: Vec::new(), linear: Some(zero), star: Some((a, a)) }, panel, 0);
    };
    assert!(!refused(&|x, a| star(x, a, 256, p.wide)));
    assert!(refused(&|x, a| star(x, a, 257, p.wide)) && refused(&|x, a| star(x, a, 1, p.narrow)));
    assert!(refused(&|x, _| _ = x.source(Family::Known(0, 0), Ring::Large, 1)));
    assert!(refused(&|x, _| x.check_ring(42)) && !refused(&|x, _| x.check_ring(41)));
    let row = |bits| {
        refused(&|x, _| {
            let (z, all) = (x.source(Family::All, Ring::Z(bits), 8), p.preparers);
            x.check_ring(22);
            x.open(Form::linear(z), all, 0);
        })
    };
    assert!(row(23) && !row(22));
}
