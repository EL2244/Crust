//! In each ring, the masks of kept places and of levels hide their values, and the pads of Verdict name the target.
#![cfg(feature = "lab")]
mod common;

use common::moves::{NOBODY, play};
use common::rings::{Bare, flat};
use common::{Moves, Turn, parties, terms};
use seed_engine::fp::P;
use seed_engine::fq::F;
use seed_engine::k::K;
use seed_engine::keys::Terms;
use seed_engine::lab::{Data, Lam};
use seed_engine::prime::Six;
use seed_engine::program::{Family, Form, Parties, Place, Program, Ring, Wire};
use seed_engine::rule;
use seed_engine::run::Run;
use std::collections::HashSet;

/// A ring of values, its check ring, and a number of lanes whose values fill eight bytes or more in whole bytes.
const RINGS: [(Ring, Ring, usize); 9] = [
    (Ring::Bit, Ring::K, 64),
    (Ring::Residue, Ring::F, 8),
    (Ring::Short, Ring::P26, 8),
    (Ring::Z(9), Ring::L(17), 8),
    (Ring::Z(41), Ring::L(41), 8),
    (Ring::P, Ring::Six, 8),
    (Ring::Large, Ring::Large6, 8),
    (Ring::K, Ring::K, 1),
    (Ring::F, Ring::F, 1),
];

/// Sixteen times this many products are kept. It gives the left factors and the place.
fn products((t, parties): (Terms, Parties), ring: Ring, lanes: usize) -> (Bare, Wire, Place) {
    let mut p = Program::new(&t, parties);
    let [x, y] = [0; 2].map(|_| p.source(Family::All, ring, 16 * lanes));
    let z = p.keep(Form::product(x, y, None), parties.preparers, 0);
    let plan = p.finish().unwrap();
    let place = plan.place_of(z);
    (Bare(plan), x, place)
}

fn zero(data: &mut Data) {
    match data {
        Data::Words(x) | Data::Wide(x) => x.fill(0),
        Data::Residues(x) => x.fill(0),
        Data::K(x) => x.fill(K::ZERO),
        Data::F(x) => x.fill(F::ZERO),
        Data::L(x) => x.fill(Lam::ZERO),
        Data::Six(x) => x.fill(Six::default()),
        Data::Large(x) => x.fill(seed_engine::large::Six::default()),
        Data::P(x) => x.fill(P::ZERO),
        Data::None => panic!("no points"),
    }
}

/// All left factors are zero, the last mask among them, and so is each value that a kept place or a level holds. A
/// reply then shows its masks alone: all its parts differ, and they are zero where the runs are changed to hold no mask.
#[test]
fn a_reply_shows_the_kept_values_only_without_masks() {
    let settings =
        [(terms(3, 1), parties(1, 3, 3)), (terms(5, 2), parties(2, 5, 5)), flat(4, 1, 1), flat(4, 1, 2)];
    for ((ring, check, lanes), (t, parties)) in RINGS.into_iter().flat_map(|r| settings.map(|s| (r, s))) {
        let (p, x, kept) = products((t, parties), ring, lanes);
        let (levels, blocks, _) = p.0.levels(check);
        assert_eq!(levels.is_empty(), !parties.folds);
        // Elements over p fill whole bytes in pairs.
        let parts = blocks.iter().map(|b| if check == Ring::P26 { b - 1 } else { 2 * b - 2 });
        let places: Vec<_> = [(kept, 16)].into_iter().chain(levels.into_iter().zip(parts)).collect();
        for bare in [None].into_iter().chain((0..places.len()).map(Some)) {
            let enter = |_, run: &mut Run| {
                if run.done() == 0 {
                    zero(run.points_mut(x));
                    bare.iter().for_each(|&i| zero(run.points_mut(p.0.parts_of(places[i].0).0.unwrap())));
                }
            };
            let (mut seen, mut zeros) = (HashSet::new(), Vec::new());
            let mut look = |turn: Turn| {
                for (i, (place, parts)) in places.iter().enumerate() {
                    if turn.step == p.0.round(*place) {
                        let mut reply = turn.replies[0][p.0.reply_at(*place, 0)].to_vec();
                        // Elements over the second prime do not fill whole bytes.
                        if check == Ring::Large6 && i > 0 {
                            let words = seed_engine::large::take(&reply, 6 * parts).unwrap();
                            reply = words.iter().flat_map(|x| x.to_le_bytes()).collect();
                        }
                        for part in reply.chunks(reply.len() / parts) {
                            if part.iter().all(|&b| b == 0) {
                                zeros.push(i);
                            } else {
                                assert!(seen.insert(part.to_vec()), "{ring:?}: a mask serves twice");
                            }
                        }
                    }
                }
            };
            let end =
                play(&t, &p, 0, Moves { rules: rule::LAST_MASK, enter: &enter, alter: None, lie: &mut look });
            assert!(end.ends.iter().all(Result::is_ok));
            assert_eq!(zeros, bare.map_or(Vec::new(), |i| vec![i; places[i].1]), "{ring:?}");
            assert_eq!(seen.len() + zeros.len(), places.iter().map(|x| x.1).sum());
        }
    }
}

/// With one blind for all, only the pads tell a party's messages toward two targets apart.
#[test]
fn the_pads_of_verdict_name_the_target() {
    for (ring, _, lanes) in RINGS {
        let (t, parties) = (terms(3, 1), parties(1, 3, 3));
        let p = products((t, parties), ring, lanes).0;
        let same = |rules| {
            let mut same = 0;
            let mut look = |turn: Turn| {
                if turn.step > p.0.rounds() {
                    let (a, b) = turn.sent[0].split_at(turn.sent[0].len() / 2);
                    same = 8 * a.iter().zip(b).filter(|(a, b)| a == b).count() / a.len();
                }
            };
            let moves =
                Moves { rules: rules | rule::BLIND_TARGET, enter: &NOBODY, alter: None, lie: &mut look };
            assert_eq!(play(&t, &p, 0, moves).passed(&[0, 1, 2]), 3);
            same
        };
        assert_eq!((same(0), same(rule::VERDICT_TARGET)), (0, 8), "{ring:?}");
    }
}
