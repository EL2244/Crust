//! The coordinator and a holder refuse a fault at each place, and not only at the last.
#![cfg(feature = "lab")]
mod common;

use common::World;
use common::play::Play;
use frazil::Abort::Malformed;
use frazil::Approval;
use frazil::coordinator::{Turn, response};
use frazil::items::Order;
use frazil::profile::{Form, PLACES, Profile};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::wire;

const S: u32 = 0b111;

fn world(form: Form) -> (World, Order) {
    let kits = 9 * (form == Form::Three) as usize;
    let w = World::ideal(&Profile::row(form, 3, 4, 1).unwrap(), Seeds::Run(5), 0);
    (w, Order { attempts: 9, kits, coins: 2, short: false, turn: 0 })
}

#[test]
fn salts_and_commit() {
    for form in [Form::Three, Form::Two] {
        let (mut w, order) = world(form);
        let made = frazil::ideal::batch(&w.ideal.take().unwrap(), &w.secret, order, &[1; 64], &[2; 64]).0;
        let sent: Vec<_> = w.parties.iter_mut().zip(made).map(|(p, x)| p.hold(x, &[3; 48])).collect();
        for j in 0..4 {
            let (mut salts, mut short, mut high) = (vec![vec![0; 64]; 4], sent.clone(), sent.clone());
            assert!(w.coordinator.request(&order, &salts).is_ok());
            salts[j].pop();
            short[j].pop();
            high[j][..3].fill(255);
            assert_eq!(w.coordinator.request(&order, &salts), Err(Malformed));
            assert_eq!(w.coordinator.hold(&[2; 64], &order, &short), Err(Malformed));
            assert_eq!(w.coordinator.hold(&[2; 64], &order, &high), Err(Malformed));
            assert_eq!(w.coordinator.free(), [0; 3]);
        }
        assert!(w.coordinator.hold(&[2; 64], &order, &sent).is_ok());
    }
}

/// Runs a list, and in this round sets seven bytes of the answer of signer j from byte at on, or drops its last byte.
fn refused(round: usize, j: usize, at: Option<usize>) -> bool {
    let (mut w, order) = world(Form::Three);
    w.batch(&mut Meter::new(4), &order).unwrap();
    let (group, mut turn) = (w.parties[0].group().clone(), w.coordinator.begin(S, b"", b"m"));
    for r in 0..3 {
        let Ok(Turn::List(entries) | Turn::Step(entries)) = turn else { panic!("a step") };
        let sign = |i: usize| w.parties[i].sign(Approval::new(&group, S, b"", b"m"), &entries[i]).unwrap();
        let mut answers: Vec<_> = (0..3).map(sign).collect();
        match at {
            Some(at) if r == round => answers[j][at..at + 7].fill(255),
            None if r == round => drop(answers[j].pop()),
            _ => {}
        }
        turn = w.coordinator.round(&answers);
        if r == round {
            return turn.err() == Some(Malformed) && w.coordinator.free() == [0, 0, 1];
        }
    }
    turn.is_err()
}

#[test]
fn answers() {
    assert!(!refused(3, 0, None));
    for j in 0..3 {
        assert!((0..3).all(|round| refused(round, j, None)) && !refused(0, j, Some(0)));
        assert!(refused(1, j, Some(0)) && refused(2, j, Some(96)) && refused(2, j, Some(96 + 37)));
    }
}

#[test]
fn points() {
    let (p, e) = (Profile::row(Form::Three, 3, 4, 1).unwrap(), vec![0; PLACES[0]]);
    for j in 0..4 {
        let mut points = vec![vec![0; wire::bytes(p.bundles(), 23)]; 4];
        points[j][..3].copy_from_slice(&[1, 0xe0, 0x7f]);
        assert_eq!(response(&p, S, &points, &e).is_some(), j == 3);
    }
}

#[test]
fn a_list_cut_at_any_place_is_refused() {
    for form in [Form::Three, Form::Two] {
        let (mut w, order) = world(form);
        w.batch(&mut Meter::new(4), &order).unwrap();
        let (x, before) = (Play::fresh(&mut w, S, b"m", 2), w.parties[0].held());
        let group = w.parties[0].group().clone();
        let ok = || Approval::new(&group, S, b"", b"m");
        for len in 1..x.out.len() {
            let refused = w.parties[0].sign(ok(), &x.out[..len]);
            assert_eq!((len, refused, w.parties[0].held()), (len, Err(Malformed), before));
        }
        assert!(w.parties[0].sign(ok(), &x.out).is_ok());
    }
}
