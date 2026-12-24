//! A coordinator or a party that cheats, on the plain engine. tests/run.rs holds the honest twins.
mod common;

use crate::common::{Ended, Probe, committee, identity, run_part};
use graupel::hash::below;
use graupel::mark::NAME;
use graupel::table::table_hash;
use graupel_fhe::opening::PRIMES;
use graupel_keygen::Abort::{self, *};
use graupel_keygen::claims::BARE_AT;
use graupel_keygen::draws::places::{A, BARE_GAMMA, G, OK, PROJECTION, S, SECRETS, SK, SK2};
use graupel_keygen::engine::Plain;
use graupel_keygen::hash::{coin_stream, label};
use graupel_keygen::rounds::{DIGIT_SUMS, LIST, MASK, POINT_BYTES, PROJECT, UPLOAD, first, of_uploaders};
use graupel_keygen::upload::TRIAL_BOUND;
use graupel_keygen::{Committee, Coordinator, Crs, Party, Step, reference_string};
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::field::{Fp, P};
use moulin_mpc::error::Abort as Refused;
use moulin_mpc::task::Task;
use moulin_mpc::wire::{len, read_into, write_values};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

const SEEDS: Seeds = Seeds::Fixed("vectors");
/// Seeds on which the key of 2 of 2 fails the key bit.
const REFUSED: Seeds = Seeds::Run(445);
/// Whole runs take some gigabytes each, so two run at a time.
static LANES: [Mutex<()>; 2] = [Mutex::new(()), Mutex::new(())];
static NEXT: AtomicUsize = AtomicUsize::new(0);

/// Which bytes a test changes: the message of a party in a round, or the reply to that round that a party gets.
#[derive(Clone, Copy, PartialEq)]
enum At {
    Message(usize, usize),
    Reply(usize, usize),
}

/// A run of 2 of n with a change, and how it ended.
fn play(
    n: usize,
    seeds: Seeds,
    trial: Option<u64>,
    change: impl Fn(At, &mut Vec<u8>) + 'static,
    probe: Probe<Plain>,
) -> Ended {
    let _lane = LANES[NEXT.fetch_add(1, Relaxed) % 2].lock().unwrap_or_else(|held| held.into_inner());
    let mut meter = Meter::new(n).with_threaded_parties();
    meter.tamper(move |hop, mut bytes| {
        if hop.from_party {
            change(At::Message(hop.step, hop.party), &mut bytes);
        } else if hop.step > 0 {
            change(At::Reply(hop.step - 1, hop.party), &mut bytes);
        }
        Some(bytes)
    });
    run_part::<Plain>(&mut meter, 0..usize::MAX, (2, n), seeds, trial, probe)
        .err()
        .expect("the run ends early")
}

/// The same on the seeds of the vectors, with no trial block.
fn cheat(n: usize, change: impl Fn(At, &mut Vec<u8>) + 'static) -> Ended {
    play(n, SEEDS, None, change, &mut |_, _, _| ())
}

/// All n parties refuse the reply to this round for one cause.
fn all_refuse(round: usize, n: usize, cause: Abort) -> Ended {
    Ended::Parties(round, vec![Some(cause); n])
}

/// Adds to value i of the values mod P that start at this byte. Two values fill eleven bytes.
fn add(bytes: &mut [u8], start: usize, i: usize, more: i64) {
    let (at, mut pair) = (start + 11 * (i / 2), Vec::<Fp>::new());
    read_into(&bytes[at..at + 11], &mut pair);
    pair[i % 2] = pair[i % 2] + Fp::from_i64(more);
    bytes[at..at + 11].copy_from_slice(&write_values(&pair));
}

/// The bytes of an uploader's own field in a round, and of the sums of two such fields.
fn uploaded(round: usize) -> [usize; 2] {
    let field = of_uploaders(round).unwrap();
    [len(&field.entry), len(&field.common_in(&first(2)))]
}

#[test]
fn a_party_serves_the_committee_that_it_was_told_alone() {
    let told = committee(SEEDS, 2, 3);
    let crs = reference_string(&told);
    let start = |committee: &Committee, asked: &Committee, who: usize| {
        let task = Coordinator::<Plain>::start(asked).unwrap().1;
        Party::<Plain>::start(&crs, &identity(SEEDS, who), committee, &[], &task, &[1; 64]).err()
    };
    assert_eq!(start(&told, &told, 0), None);
    for other in [Committee { threshold: 3, ..told.clone() }, Committee { order: 1, ..told.clone() }] {
        assert_eq!(start(&told, &other, 0), Some(Engine(Refused::Task)));
    }
    assert_eq!(start(&told, &told, 3), Some(Committee), "a party outside the committee");
    let four = committee(SEEDS, 2, 4);
    assert_eq!(start(&four, &four, 0), Some(Engine(Refused::Task)), "a reference string for three parties");
    let with = |change: fn(&mut Committee)| {
        let mut changed = told.clone();
        change(&mut changed);
        (start(&changed, &told, 0), Coordinator::<Plain>::start(&changed).err())
    };
    let faults: [fn(&mut Committee); 7] = [
        |c| c.threshold = 1,
        |c| c.threshold = 4,
        |c| c.keys[2] = c.keys[1].clone(),
        |c| c.keys[2][..2].fill(255),
        |c| c.keys[1] = c.keys[0].clone(),
        |c| c.keys[1][..2].fill(255),
        |c| c.keys[2][48..96].fill(0),
    ];
    faults.into_iter().for_each(|fault| assert_eq!(with(fault), (Some(Committee), Some(Committee))));
    let sized = |n| Coordinator::<Plain>::start(&committee(SEEDS, 2, n)).err();
    assert_eq!([sized(128), sized(129)], [None, Some(Committee)]);
}

/// The name of a record of another key at this committee and number.
fn name(committee: &Committee, party: u8) -> [u8; NAME] {
    let mut name = [party; NAME];
    name[64..128].copy_from_slice(&committee.hash());
    name
}

#[test]
fn a_place_that_holds_a_share_starts_no_run() {
    let told = committee(SEEDS, 2, 3);
    let (crs, task) = (reference_string(&told), Coordinator::<Plain>::start(&told).unwrap().1);
    let start = |standing: &[[u8; NAME]]| {
        Party::<Plain>::start(&crs, &identity(SEEDS, 1), &told, standing, &task, &[1; 64]).err()
    };
    let other = Committee { order: 1, ..told.clone() };
    assert_eq!(start(&[name(&told, 1), name(&told, 3), name(&other, 2)]), None);
    assert_eq!(start(&[name(&other, 2), name(&told, 2), name(&told, 3)]), Some(Committee));
}

#[test]
fn a_place_that_took_a_share_meanwhile_takes_no_second_one() {
    let _lane = LANES[NEXT.fetch_add(1, Relaxed) % 2].lock().unwrap_or_else(|held| held.into_inner());
    let told = committee(SEEDS, 2, 2);
    let (crs, (mut coordinator, task)) =
        (reference_string(&told), Coordinator::<Plain>::start(&told).unwrap());
    let mut parties = [0, 1].map(|place| {
        let fresh = SEEDS.get("keygen fresh", place, 0);
        let (party, message) =
            Party::<Plain>::start(&crs, &identity(SEEDS, place), &told, &[], &task, &fresh).unwrap();
        (party.with_trial(None), message)
    });
    // Another run has written a share for the second place. The first place stands under another committee alone.
    let standing = [name(&Committee { order: 1, ..told.clone() }, 1), name(&told, 2)];
    let mut ends = Vec::new();
    while ends.is_empty() {
        (0..2).for_each(|place| coordinator.take(place, &parties[place].1).unwrap());
        let replies = coordinator.close(&crs).unwrap();
        for (place, (party, message)) in parties.iter_mut().enumerate() {
            match party.round(&crs, &replies.to(place)).unwrap() {
                Step::Send(bytes) => *message = bytes,
                Step::Listen => unreachable!("both parties upload"),
                Step::Store(stored) => {
                    assert_eq!(*stored.table_hash(), table_hash(stored.table()));
                    ends.push(stored.admit(&standing).err());
                }
            }
        }
    }
    assert_eq!(ends, [None, Some(Committee)]);
}

#[test]
fn a_party_that_refused_takes_no_further_reply() {
    let told = committee(SEEDS, 2, 2);
    let (crs, task) = (reference_string(&told), Coordinator::<Plain>::start(&told).unwrap().1);
    let mut party = Party::<Plain>::start(&crs, &identity(SEEDS, 0), &told, &[], &task, &[1; 64]).unwrap().0;
    let refusals = [party.round(&crs, &[]).err(), party.round(&crs, &[]).err()];
    assert_eq!(refusals, [Some(Engine(Refused::Form)), Some(Engine(Refused::OutOfTurn))]);
}

#[test]
fn each_round_of_the_engine_tests_the_reference_string() {
    let told = committee(SEEDS, 2, 2);
    let (crs, (mut coordinator, task)) =
        (reference_string(&told), Coordinator::<Plain>::start(&told).unwrap());
    let mut parties = [0, 1].map(|place| {
        let (party, message) =
            Party::<Plain>::start(&crs, &identity(SEEDS, place), &told, &[], &task, &[1; 64]).unwrap();
        coordinator.take(place, &message).unwrap();
        party
    });
    let replies = coordinator.close(&crs).unwrap();
    assert!(parties[0].round(&crs, &replies.to(0)).is_ok());
    assert_eq!(parties[1].round(&Crs::new(), &replies.to(1)).err(), Some(Engine(Refused::Task)));
}

#[test]
fn a_false_opening_in_the_program_fails_the_final_check() {
    let ended = cheat(2, |at, bytes| {
        if at == At::Message(8, 1) {
            add(bytes, 0, 1_000, 1);
        }
    });
    assert_eq!(ended, all_refuse(21, 2, Engine(Refused::Openings)));
}

#[test]
fn each_bit_must_be_one() {
    let ended = cheat(2, |at, bytes| {
        if let At::Reply(MASK, party) = at {
            add(bytes, 0, SECRETS + party, -1);
        }
    });
    assert_eq!(ended, all_refuse(MASK, 2, KeyRefused));
}

#[test]
fn uploads_of_another_form_are_refused() {
    // A sum out of range, a byte too many at the party that gets no dealt point, and a dealt point out of range.
    let ended = cheat(3, |at, bytes| match at {
        At::Reply(UPLOAD, 0) => bytes[1_000..1_007].fill(255),
        At::Reply(UPLOAD, 1) => bytes.push(0),
        At::Reply(UPLOAD, 2) => bytes[uploaded(UPLOAD)[1]..][..7].fill(255),
        _ => {}
    });
    assert_eq!(ended, all_refuse(UPLOAD, 3, Engine(Refused::Form)));
}

#[test]
fn the_coordinator_takes_each_due_message_once() {
    let refused = Err(Engine(Refused::Message));
    let mut probe = |round, coordinator: &mut Coordinator<Plain>, messages: &[Vec<u8>]| {
        if round == MASK {
            let crs = reference_string(&committee(SEEDS, 2, 3));
            assert_eq!(coordinator.close(&crs).err(), Some(Engine(Refused::OutOfTurn)));
            assert_eq!(coordinator.take(3, &messages[0]), refused);
            assert_eq!(
                [coordinator.take(0, &messages[0]), coordinator.take(0, &messages[0])],
                [Ok(()), refused]
            );
        } else if round == UPLOAD {
            assert_eq!(coordinator.take(2, &[0; POINT_BYTES]), refused, "a party that does not upload");
            let mut forged = messages[0].clone();
            forged[1_000..1_007].fill(255);
            assert_eq!([coordinator.take(0, &forged), coordinator.take(0, &messages[0])], [refused, Ok(())]);
        }
    };
    let short = |at, bytes: &mut Vec<u8>| {
        if at == At::Message(UPLOAD, 1) {
            bytes.truncate(POINT_BYTES);
        }
    };
    assert_eq!(play(3, SEEDS, None, short, &mut probe), Ended::Coordinator(UPLOAD, Engine(Refused::Message)));
}

#[test]
fn the_trial_block_must_leave_room() {
    // The honest twin passes at the specification's bound, and no honest table has two bits more. One party is cut off, so that one block is evaluated.
    let cut = |at, bytes: &mut Vec<u8>| {
        if at == At::Reply(UPLOAD, 1) {
            bytes.clear();
        }
    };
    let causes = vec![Some(Table(graupel::Abort::NoiseTooLarge)), Some(Engine(Refused::Form))];
    assert_eq!(
        play(2, SEEDS, Some(TRIAL_BOUND - (2 << 52)), cut, &mut |_, _, _| ()),
        Ended::Parties(UPLOAD, causes)
    );
}

#[test]
fn a_refused_key_cannot_be_opened_as_passed() {
    assert_eq!(play(2, REFUSED, None, |_, _| (), &mut |_, _, _| ()), all_refuse(MASK, 2, KeyRefused));
    let raised = |at, bytes: &mut Vec<u8>| {
        if at == At::Message(MASK, 1) {
            add(bytes, 0, SECRETS + 1, 1);
        }
    };
    assert_eq!(
        play(2, REFUSED, None, raised, &mut |_, _, _| ()),
        all_refuse(31, 2, Engine(Refused::MacCheck))
    );
}

/// A run of 2 of 2 in which the first party alone sees one value of this reply moved by 1.
fn two_views(round: usize, start: usize) -> Ended {
    cheat(2, move |at, bytes| {
        if at == At::Reply(round, 0) {
            add(bytes, start, 0, 1);
        }
    })
}

#[test]
fn two_views_part_the_parties_at_the_next_echo() {
    // The value belongs to K2, and passes that test.
    assert_eq!(two_views(PROJECT, uploaded(PROJECT)[1]), all_refuse(DIGIT_SUMS, 2, Engine(Refused::Echo)));
}

#[test]
fn the_shares_of_round_26_open_on_one_view_alone() {
    // One party sees another sum in a row. The pads then stay on the shares of K2, which would open without them.
    let ended = cheat(2, |at, bytes| {
        if at == At::Reply(UPLOAD, 0) {
            bytes[1_000] ^= 1;
        }
    });
    assert_eq!(ended, all_refuse(PROJECT, 2, LongMasks));
}

#[test]
fn each_length_is_tested() {
    // One value grows, so that the squared norm lies above the cap for two uploaders and below that for three.
    let ended = cheat(3, |at, bytes| match at {
        At::Reply(PROJECT, 0) => {
            let word = u32::from_le_bytes(bytes[..4].try_into().unwrap()) + 34_600;
            bytes[..4].copy_from_slice(&word.to_le_bytes());
        }
        At::Reply(PROJECT, 1) => add(bytes, uploaded(PROJECT)[1], 3, 2_540_000_000),
        At::Reply(PROJECT, 2) => add(bytes, uploaded(PROJECT)[1], PROJECTION + 3, 20_300_000_000),
        _ => {}
    });
    assert_eq!(ended, Ended::Parties(PROJECT, vec![Some(LongErrors), Some(LongMasks), Some(FarGamma)]));
}

#[test]
fn a_long_digit_sum_is_refused() {
    // The first sum moves to 21 times 2^35, between the caps for two uploaders and for three, and the total holds.
    let ended = cheat(3, |at, bytes| {
        if let At::Reply(DIGIT_SUMS, _) = at {
            let mut first = Vec::<Fp>::new();
            read_into(&bytes[..11], &mut first);
            let x = ((21 << 35) - first[0].centred()) / 3;
            add(bytes, 0, 0, 3 * x);
            add(bytes, 0, 1, -x);
        }
    });
    assert_eq!(ended, all_refuse(DIGIT_SUMS, 3, FalseClaim));
}

#[test]
fn a_false_row_fails_its_claims() {
    let ended = cheat(2, |at, bytes| {
        if at == At::Message(UPLOAD, 1) {
            bytes[200_000_000] ^= 1;
        }
    });
    assert_eq!(ended, all_refuse(DIGIT_SUMS, 2, FalseClaim));
}

#[test]
fn points_of_a_higher_degree_fail_the_test_of_shares() {
    // The points of parties 1 and 3 travel. They move by x (x - 2), so that the value at 0 stays true at degree 2.
    let ended = cheat(3, |at, bytes| {
        if let At::Reply(UPLOAD, party @ (0 | 2)) = at {
            let (start, p) = (uploaded(UPLOAD)[1], PRIMES[0] as u32);
            let word = u32::from_le_bytes(bytes[start..start + 4].try_into().unwrap());
            let moved = ((word & 0x0fff_ffff) + if party == 0 { p - 1 } else { 3 }) % p;
            bytes[start..start + 4].copy_from_slice(&(word & 0xf000_0000 | moved).to_le_bytes());
        }
    });
    assert_eq!(ended, all_refuse(LIST, 3, FalseShares));
}

/// A run of 2 of 2 in which the second party's message of this round is changed.
fn in_message(round: usize, change: fn(&mut Vec<u8>)) -> Ended {
    cheat(2, move |at, bytes| {
        if at == At::Message(round, 1) {
            change(bytes);
        }
    })
}

#[test]
fn small_shifts_of_opened_values_fail_the_mac_check() {
    let mac = all_refuse(31, 2, Engine(Refused::MacCheck));
    // A value of K2, and one of K3.
    assert_eq!(in_message(PROJECT, |bytes| add(bytes, uploaded(PROJECT)[0], 5, 1)), mac);
    assert_eq!(in_message(PROJECT, |bytes| add(bytes, uploaded(PROJECT)[0], PROJECTION + 5, 1)), mac);
}

/// A short vector of the lattice that these rows span, by the reduction of Lenstra, Lenstra and Lovász. Inner
/// products are exact, and their quotients are taken in doubles, which six rows allow.
fn short(mut rows: Vec<[i128; 6]>) -> [i128; 6] {
    let dot = |a: &[i128; 6], b: &[i128; 6]| (0..6).map(|i| a[i] * b[i]).sum::<i128>() as f64;
    let orthogonal = |rows: &[[i128; 6]]| {
        let (mut r, mut mu) = ([[0.0; 6]; 6], [[0.0; 6]; 6]);
        for i in 0..6 {
            for j in 0..=i {
                r[i][j] = dot(&rows[i], &rows[j]) - (0..j).map(|k| mu[j][k] * r[i][k]).sum::<f64>();
                mu[i][j] = r[i][j] / r[j][j];
            }
        }
        (r, mu)
    };
    let mut k = 1;
    while k < 6 {
        while let Some(j) = (0..k).rev().find(|&j| orthogonal(&rows).1[k][j].abs() > 0.51) {
            let (times, other) = (orthogonal(&rows).1[k][j].round() as i128, rows[j]);
            (0..6).for_each(|i| rows[k][i] -= times * other[i]);
        }
        let (r, mu) = orthogonal(&rows);
        if r[k][k] < (0.75 - mu[k][k - 1] * mu[k][k - 1]) * r[k - 1][k - 1] {
            rows.swap(k, k - 1);
            k = (k - 1).max(1);
        } else {
            k += 1;
        }
    }
    rows[0]
}

/// Six moves (+3x, -x) on pairs of digit sums of the first claim, which keep its total and cancel under these weights.
fn cancelling(weights: &[u64]) -> [i128; 6] {
    let weight = |digit: usize, l: usize| Fp::reduce(weights[3 * (2 + 2 * PROJECTION + digit) + l]);
    let mut m = [0, 1, 2].map(|l| {
        std::array::from_fn::<_, 6, _>(|i| Fp::from_i64(3) * weight(2 * i, l) - weight(2 * i + 1, l))
    });
    // Elimination makes the last three columns the identity, so the first three unknowns fix the others.
    for l in 0..3 {
        let scale = m[l][3 + l].inv();
        m[l] = m[l].map(|x| x * scale);
        for other in (0..3).filter(|&other| other != l) {
            let (factor, row) = (m[other][3 + l], m[l]);
            (0..6).for_each(|i| m[other][i] = m[other][i] - factor * row[i]);
        }
    }
    let mut rows = vec![[0; 6]; 6];
    for i in 0..3 {
        (rows[i][i], rows[3 + i][3 + i]) = (1, P as i128);
        (0..3).for_each(|l| rows[i][3 + l] = (-m[l][i]).value() as i128);
    }
    let x = short(rows);
    let meets =
        |l: usize| (0..6).fold(Fp::ZERO, |sum, i| sum + m[l][i] * Fp::from_i64(x[i] as i64)) == Fp::ZERO;
    assert!((0..3).all(meets) && x != [0; 6] && x.iter().all(|x| x.abs() < 1 << 30));
    x
}

#[test]
fn the_weights_of_the_forms_come_after_the_digit_sums() {
    // The coordinator moves digit sums so that they cancel under weights from omega_3, the last coin that it has seen.
    let task =
        Task::read(*b"graupel1", &Coordinator::<Plain>::start(&committee(SEEDS, 2, 2)).unwrap().1).unwrap();
    let (sid, coin) = (Mutex::new([0; 64]), Mutex::new(Vec::new()));
    let ended = cheat(2, move |at, bytes| match at {
        At::Reply(0, 0) => *sid.lock().unwrap() = task.sid(&bytes[..128]),
        At::Reply(27, 0) => read_into(&bytes[..66], &mut coin.lock().unwrap()),
        At::Reply(DIGIT_SUMS, _) => {
            let stream = coin_stream(label::FORMS, &sid.lock().unwrap(), &coin.lock().unwrap(), 0);
            let x = cancelling(&below(stream, 3 * (2 + 2 * PROJECTION + 12), P));
            for i in 0..6 {
                add(bytes, 0, 2 * i, 3 * x[i] as i64);
                add(bytes, 0, 2 * i + 1, -x[i] as i64);
            }
        }
        _ => {}
    });
    assert_eq!(ended, all_refuse(31, 2, Engine(Refused::MacCheck)));
}

#[test]
fn a_false_coin_fails_the_mac_check() {
    assert_eq!(in_message(25, |bytes| add(bytes, 0, 0, 1)), all_refuse(31, 2, Engine(Refused::MacCheck)));
}

#[test]
fn false_parts_of_the_key_fail_their_claims() {
    // A false part of t, and a false projection of the tie.
    let claim = all_refuse(DIGIT_SUMS, 2, FalseClaim);
    assert_eq!(in_message(UPLOAD, |bytes| *bytes.last_mut().unwrap() ^= 1), claim);
    assert_eq!(in_message(PROJECT, |bytes| bytes[uploaded(PROJECT)[0] - PROJECTION * 38 / 8] ^= 1), claim);
}

#[test]
#[ignore = "slow: four more whole runs on checks that other tests hold"]
fn other_false_values_fail_the_checks_that_cover_them() {
    // A false opened value on the square of the main key, a false difference on Gamma, and two more coins.
    let claim = all_refuse(DIGIT_SUMS, 2, FalseClaim);
    assert_eq!(in_message(MASK, |bytes| add(bytes, 0, SK2.start + 9, 1)), claim);
    assert_eq!(in_message(MASK, |bytes| add(bytes, 0, BARE_AT + BARE_GAMMA.start + 9, 1)), claim);
    assert_eq!(in_message(LIST, |bytes| add(bytes, 0, 11, 1)), all_refuse(31, 2, Engine(Refused::MacCheck)));
    assert_eq!(two_views(27, 0), all_refuse(DIGIT_SUMS, 2, Engine(Refused::Echo)));
}

#[test]
#[ignore = "slow: two more whole runs, which guard no check"]
fn opened_values_at_the_ends_of_their_range_cause_no_panic() {
    let far = |places: Vec<usize>| {
        cheat(2, move |at, bytes| {
            if at == At::Message(MASK, 1) {
                places.iter().for_each(|&i| add(bytes, 0, i, 15 << 39));
            }
        })
    };
    let keys = [SK.start..SK.start + 300, OK.start..OK.start + 300, G.start..G.end + 300, S];
    assert_eq!(far(keys.into_iter().flatten().collect()), all_refuse(DIGIT_SUMS, 2, FalseClaim));
    assert_eq!(far(A.collect()), all_refuse(PROJECT, 2, FarGamma));
}
