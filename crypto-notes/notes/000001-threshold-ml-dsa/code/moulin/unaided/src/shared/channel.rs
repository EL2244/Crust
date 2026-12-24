//! The checks of dealing and of resharing on replies, each beside an honest twin.
use crate::channel::{Channel, PAIR_KEY, Round};
use crate::coins::Key;
use crate::convert::share_out;
use crate::deal::{Encapsulated, Points, test_degree};
use crate::field::Fp;
use crate::hash::Uniform;
use crate::keygen::program::dealing_weights;
use crate::labels::Echo;
use crate::parties::Side;
use crate::rounds;
use crate::testing::{channels, coins, committee, landed, tape};
use crate::toss::Coin;
use crate::wire::{Field, Route, Vector, write_values};
use crate::{Abort, Kind, NAME, Secret, Task};

#[test]
fn a_key_out_of_range_is_refused_and_an_erased_key_draws_nothing() {
    let (parties, good) = (channels(2), committee(2, 2, 1).1);
    let mut bytes = good.bytes().to_vec();
    bytes[3 + 1_568..][..2].fill(255);
    let (bad, mut coins) = (crate::Committee::read(&bytes).unwrap(), coins(&parties[0]));
    assert!(Encapsulated::new(&parties[0], &good, &good, &coins).is_ok());
    assert_eq!(Encapsulated::new(&parties[0], &bad, &bad, &coins).err(), Some(Abort::KemKey));
    coins.erase(Key::Early);
    assert_eq!(coins.early(b"kem", 2).err(), Some(Abort::OutOfTurn));
    assert!(coins.dither(0, &[0; 64]).is_ok() && coins.check(&[0; 64], &[]).is_ok());
    coins.erase(Key::Dither);
    coins.erase(Key::Check);
    assert!(coins.dither(0, &[0; 64]).is_err() && coins.check(&[0; 64], &[]).is_err());
}

#[test]
fn a_key_out_of_range_is_refused_before_other_keys() {
    let with = |order: u64, bad: usize| {
        let mut bytes = committee(2, 3, order).1.bytes().to_vec();
        bytes[3 + 1_568 * bad..][..2].fill(255);
        crate::Committee::read(&bytes).unwrap()
    };
    let (party, [old, new]) = (channels(3).remove(0), [1, 2].map(|order| committee(2, 3, order).1));
    assert_eq!(Encapsulated::new(&party, &with(1, 1), &old, &coins(&party)).err(), Some(Abort::KemKey));
    let (kind, name, resharing) = (Kind::Reshare, Some([2; 64]), Some([[3; 64]; 2]));
    let task =
        Task { design: NAME, kind, attempts: 0, committee: [1; 64], signers: vec![1, 2], name, resharing };
    let dealer = Channel::party(task, 3, 0, Secret::new(vec![0; 5 * PAIR_KEY]), None);
    let sent = |new| Encapsulated::new(&dealer, &old, new, &coins(&dealer)).err();
    assert_eq!([sent(&new), sent(&with(2, 0))], [None, Some(Abort::KemKey)]);
}

#[test]
fn points_of_too_high_a_degree_are_refused() {
    let run = |t: usize| {
        let mut parties = channels(3);
        let square = |x: i64| write_values(&[Fp::from_i64(x * x); rounds::TESTS_P]);
        let round =
            |i| Round::new(rounds::deal_test(Side::Signers, 0), vec![square(0), square(i), Vec::new()]);
        test_degree(&landed(&mut parties, vec![round(1), round(2), round(3)])[0], t).err()
    };
    assert_eq!((run(3), run(2)), (None, Some(Abort::DegreeModP)));
}

/// A vector on the first k + 1 places that the first k vectors weigh to 0.
fn unseen_by(weights: &[Vec<Fp>], k: usize) -> Vec<Fp> {
    let mut rows = Vec::from_iter(weights[..k].iter().map(|w| w[..=k].to_vec()));
    for i in 0..k {
        let (pivot, over) = (rows[i].clone(), rows[i][i].inv());
        for (r, row) in rows.iter_mut().enumerate() {
            let by = if r == i { Fp::ONE - over } else { row[i] * over };
            row.iter_mut().zip(&pivot).for_each(|(x, &p)| *x = *x - by * p);
        }
    }
    rows.iter().map(|row| -row[k]).chain([Fp::ONE]).collect()
}

#[test]
fn a_false_dealing_that_the_first_sums_miss_is_refused_by_a_later_one() {
    let toss = Coin::on([1; 64], 4, [2; 64]);
    let dealt = tape("dealt").uniform::<Fp>(rounds::DEALT_P);
    let said = |values: &[Fp]| {
        let mut points = Points::zero();
        points.mod_p.copy_from_slice(values);
        points.test_values(&toss).unwrap()
    };
    // Three receivers at threshold 2, where the second holds its points plus an error.
    let run = |error: &[Fp]| {
        let mut points = share_out(&dealt, 2, 3, &mut tape("coefficients")).unwrap();
        points[1].iter_mut().zip(error).for_each(|(x, &e)| *x = *x + e);
        let round = |i: usize| {
            let sums = if i == 0 { said(&dealt) } else { write_values(&[Fp::ZERO; rounds::TESTS_P]) };
            Round::new(rounds::deal_test(Side::Signers, 0), vec![sums, said(&points[i]), Vec::new()])
        };
        let replies = landed(&mut channels(3), vec![round(0), round(1), round(2)]);
        (replies[0].listed::<Fp>(1), test_degree(&replies[0], 2).err())
    };
    let (honest, verdict) = run(&[]);
    assert_eq!(verdict, None);
    for k in [3, 5] {
        let (listed, verdict) = run(&unseen_by(&dealing_weights(&toss).unwrap(), k));
        let second = rounds::TESTS_P..rounds::TESTS_P + k;
        assert!(listed[second.clone()] == honest[second], "the first {k} sums miss the error");
        assert_eq!(verdict, Some(Abort::DegreeModP), "an error that {k} sums miss");
    }
}

#[test]
fn new_parties_take_a_seed_only_if_all_signers_sent_it() {
    let run = |seeds: [u8; 3]| {
        let field = Field::new(Route::Echo(Echo::Handed), &[Vector::bytes(64)]);
        let rounds = Vec::from_iter(seeds.map(|seed| Round::new(vec![field.clone()], vec![vec![seed; 64]])));
        crate::reshare::join::handed_seed(&landed(&mut channels(3), rounds)[0])
    };
    assert_eq!([[5; 3], [5, 5, 6], [5, 6, 5]].map(run), [Ok([5; 64]), Err(Abort::Echo), Err(Abort::Echo)]);
}
