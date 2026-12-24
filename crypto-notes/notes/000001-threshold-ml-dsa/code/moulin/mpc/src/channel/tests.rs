//! Each check on replies, tosses and MAC checks, beside an honest twin.
use super::*;
use crate::check::MacCheck;
use crate::commitment;
use crate::field::Fp;
use crate::gather::Gather;
use crate::testing::{carry, channels, coins, landed, rows, tape};
use crate::toss::Tosses;
use crate::wire::write_values;

fn echo(value: u8) -> Round {
    let fields = vec![Field::new(Route::Echo(Echo::Handed), &[Vector::bytes(1)]), Field::values(1)];
    Round::new(fields, vec![vec![value], write_values(&[Fp::ONE])])
}

#[test]
fn a_reply_is_checked_for_form_own_entry_and_tags() {
    // The reply to place 0 holds three entries, a sum of six bytes and two tags.
    let verdict = |change: fn(&mut Vec<u8>)| {
        let mut parties = channels(3);
        let mut reply = carry(&mut parties, vec![echo(1), echo(2), echo(3)]).swap_remove(0);
        change(&mut reply);
        parties[0].receive(&reply).err()
    };
    assert_eq!(verdict(|_| ()), None);
    assert_eq!(verdict(|reply| reply.push(0)), Some(Abort::Form));
    assert_eq!(verdict(|reply| reply.truncate(2)), Some(Abort::Form));
    assert_eq!(verdict(|reply| reply[3..9].fill(255)), Some(Abort::Form));
    assert_eq!(verdict(|reply| reply[0] = 7), Some(Abort::OwnEntry));
    assert_eq!(verdict(|reply| reply[1] = 7), Some(Abort::Echo));
    assert_eq!(verdict(|reply| reply[9] ^= 1), Some(Abort::Echo));
}

#[test]
fn an_echo_fails_after_two_views_and_a_reply_serves_once() {
    let mut parties = channels(2);
    let replies = carry(&mut parties, vec![echo(1), echo(2)]);
    assert!(parties[0].receive(&replies[0]).is_ok());
    assert_eq!(parties[0].receive(&replies[0]).err(), Some(Abort::OutOfTurn));
    let mut other = replies[1].clone();
    other[2] ^= 1;
    assert!(parties[1].receive(&other).is_ok());
    let replies = carry(&mut parties, vec![echo(1), echo(2)]);
    assert_eq!(parties[0].receive(&replies[0]).err(), Some(Abort::Echo));
}

#[test]
fn the_coordinator_takes_one_message_of_the_form_from_each_place() {
    let parties = channels(2);
    let (message, mut gather) =
        (parties[0].message(&echo(1)), Gather::new(echo(1).fields, parties[0].parties.clone()));
    assert_eq!(gather.take(0, &message[1..]).err(), Some(Abort::Message));
    assert_eq!(gather.take(2, &message).err(), Some(Abort::Message));
    assert_eq!(gather.take(0, &message), Ok(()));
    assert_eq!(gather.take(0, &message).err(), Some(Abort::Message));
}

#[test]
fn shares_of_zero_cancel_on_one_input_alone() {
    let parties = channels(6);
    let total = |odd: &[u8]| {
        let mut sum = [Fp::ZERO; 5];
        for party in &parties {
            let input = if party.place == 4 { odd } else { b"in" };
            party.add_zero(labels::PREP, &[input.to_vec()], &mut sum);
        }
        sum
    };
    assert!(total(b"in") == [Fp::ZERO; 5]);
    assert!(total(b"other").iter().all(|&x| x != Fp::ZERO));
}

#[test]
fn a_commitment_opens_for_its_sender_and_echo_alone() {
    let parties = channels(2);
    let (sent, rnd) = commitment::commit(&parties[0], Echo::SeedOpen, b"value", &mut tape("rnd"));
    let open = |place, echo, rnd: &[u8]| commitment::open(&parties[1], place, echo, &sent, rnd, 5);
    assert_eq!(open(0, Echo::SeedOpen, &rnd), (b"value".to_vec(), true));
    assert!(
        !open(1, Echo::SeedOpen, &rnd).1
            && !open(0, Echo::KeyOpen, &rnd).1
            && !open(0, Echo::SeedOpen, &[0; 64]).1
    );
}

#[test]
fn a_toss_needs_each_opening() {
    let run = |liar: Option<usize>| {
        let mut parties = channels(2);
        let mut tosses = [Tosses::new(1, 2), Tosses::new(1, 2)];
        let field = Field::new(Route::Listed, &[commitment::form(64), commitment::form(64)].concat());
        let entry = |i: usize| vec![tosses[i].draw(&parties[i], &coins(&parties[i])).unwrap()];
        let first = Vec::from_iter([0, 1].map(entry).map(|data| Round::new(vec![field.clone()], data)));
        landed(&mut parties, first)
            .iter()
            .zip(&mut tosses)
            .for_each(|(landed, tosses)| tosses.keep(landed, 0));
        let field = Field::new(Route::Echo(Echo::Toss(2)), &commitment::opening_form());
        let openings = [0, 1].map(|i| tosses[i].opening(if liar == Some(i) { 1 } else { 2 }));
        let second = Vec::from_iter(openings.map(|opening| Round::new(vec![field.clone()], vec![opening])));
        let last = landed(&mut parties, second);
        [0, 1].map(|i| tosses[i].open(&parties[i], &last[i], 2).err())
    };
    assert_eq!(run(None), [None; 2]);
    assert_eq!([run(Some(0)), run(Some(1))], [[Some(Abort::Opening); 2]; 2]);
}

#[test]
fn a_mac_check_needs_true_values_and_true_openings() {
    let run = |error: Fp, liar: Option<usize>, moved: Option<usize>| {
        let (mut parties, echoes) = (channels(2), [Echo::LoadCommit, Echo::LoadOpen]);
        let openings = rows::dealt(2, 3).map(|rows| rows.elements(&[crate::field::F3::ZERO; 2]));
        let mut values = crate::testing::sum(&[openings[0].shares().to_vec(), openings[1].shares().to_vec()]);
        values[0] = values[0] + error;
        let commit = |(party, set)| {
            MacCheck::commit(party, &coins(party), echoes, vec![(set, values.clone())]).unwrap()
        };
        let (mut checks, mut first): (Vec<_>, Vec<Round>) = parties.iter().zip(openings).map(commit).unzip();
        // A party may commit to any share. One bit of the masked value moves one coordinate of it.
        moved.into_iter().for_each(|l| first[1].data[0][64 + 44 * l / 8] ^= 1 << (44 * l % 8));
        let open = |(check, landed): (&mut MacCheck, Landed)| check.open(landed, &[]);
        let mut second = Vec::from_iter(checks.iter_mut().zip(landed(&mut parties, first)).map(open));
        liar.into_iter().for_each(|i| second[i].data[0][0] ^= 1);
        let last = landed(&mut parties, second);
        checks[0].settle(&parties[0], &last[0]).err()
    };
    assert_eq!(run(Fp::ZERO, None, None), None);
    assert_eq!(run(Fp::ONE, None, None), Some(Abort::MacCheck));
    assert_eq!([0, 1].map(|i| run(Fp::ZERO, Some(i), None)), [Some(Abort::Opening); 2]);
    assert_eq!([0, 1, 2].map(|l| run(Fp::ZERO, None, Some(l))), [Some(Abort::MacCheck); 3]);
}

#[test]
fn a_value_past_64_bits_is_not_cut_to_fit() {
    let written = |values: [u128; 2]| {
        let write = || crate::wire::write_long(Vector::integers(2, 64), &mut Vec::new(), &values);
        std::panic::catch_unwind(write).is_ok()
    };
    assert_eq!([[1 << 63, 0], [1 << 64, 0], [1 << 64, 1 << 64]].map(written), [true, false, false]);
}

#[test]
fn a_listed_field_takes_a_second_form() {
    let _ = Field::new(Route::Listed, &[Vector::bytes(8)]).with_new_entry(&[Vector::bytes(3)]);
}

#[test]
#[should_panic(expected = "one form of entry")]
fn a_handed_field_takes_no_second_form() {
    let _ = Field::new(Route::Handed, &[Vector::bytes(8)]).with_new_entry(&[Vector::bytes(3)]);
}
