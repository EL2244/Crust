//! Key generation of threshold BLS against cheating dealers, a cheating coordinator and malformed input.

mod common;

use common::blst_verifies;
use yardsticks::Error;
use yardsticks::bls::{Group, KeyShare, MinPk, MinSig, Sums};
use yardsticks::bls_keygen::{self as keygen, HostKey, Session};

const T: usize = 3;
const N: usize = 5;
/// Bytes of a commitment and of a log under MinPk.
const COMMITMENT: usize = 1 + 48 * T;
const LOG: usize = 32 + COMMITMENT + 3 + 97 * N + 64;

fn hosts(n: usize) -> (Vec<HostKey>, Vec<[u8; 64]>) {
    let mut keys: Vec<HostKey> = (0..n).map(|i| HostKey::new(&[i as u8; 32])).collect();
    keys.sort_by_key(HostKey::public);
    let public = keys.iter().map(HostKey::public).collect();
    (keys, public)
}

/// The places at which the messages of a run may be changed, in the order of the run.
#[derive(Clone, Copy, PartialEq)]
enum At {
    Dealings,
    Shares,
    Answers,
    Gathered,
    Logs,
    Delivered,
}

type Keys<V> = (Group<V>, Vec<(KeyShare<V>, Vec<u8>)>);

/// Runs a ceremony, and returns the coordinator's group with the shares and keys, or the first refusal.
fn run<V: Sums>(
    number: u64,
    (t, n): (usize, usize),
    change: &mut dyn FnMut(At, &mut Vec<Vec<u8>>),
) -> Result<Keys<V>, Error> {
    let (keys, public) = hosts(n);
    let session = Session::<V>::new(number, t as u16, &public)?;
    let (states, mut dealings): (Vec<_>, Vec<_>) =
        keys.iter().map(|key| keygen::start(&session, key, &[7; 32]).unwrap()).unzip();
    assert!(dealings[t..].iter().all(Vec::is_empty));
    dealings.truncate(t);
    change(At::Dealings, &mut dealings);
    let mut shares = keygen::route_dealings(&session, &dealings)?;
    change(At::Shares, &mut shares);
    let (mut parties, mut answers) = (Vec::new(), Vec::new());
    for (state, shares) in states.into_iter().zip(&shares) {
        let (party, answer) = state.acknowledge(shares)?;
        parties.push(party);
        answers.push(answer);
    }
    change(At::Answers, &mut answers);
    let mut gathered = keygen::route_answers(&session, &answers)?;
    change(At::Gathered, &mut gathered);
    let mut logs = Vec::new();
    for (party, answers) in parties.iter_mut().zip(&gathered) {
        logs.push(party.log(answers)?);
    }
    let mut delivered = vec![logs.concat(); n];
    change(At::Logs, &mut logs);
    let group = keygen::group(&session, &logs, &[0; 32])?;
    change(At::Delivered, &mut delivered);
    let mut shares = Vec::new();
    for (party, logs) in parties.into_iter().zip(&delivered) {
        shares.push(party.finish(logs).map_err(|(_, error)| error)?);
    }
    Ok((group, shares))
}

/// A run at 3 of 5 with one change.
fn changed(at: At, change: impl Fn(&mut Vec<Vec<u8>>)) -> Result<(), Error> {
    run::<MinPk>(0, (T, N), &mut |place, messages| {
        if place == at {
            change(messages)
        }
    })
    .map(|_| ())
}

/// The messages at one place of an honest run with this number.
fn seen(number: u64, at: At) -> Vec<Vec<u8>> {
    let mut kept = Vec::new();
    run::<MinPk>(number, (T, N), &mut |place, messages| {
        if place == at {
            kept = messages.clone()
        }
    })
    .unwrap();
    kept
}

fn signs<V: Sums>() {
    for (t, n) in [(2, 2), (2, 3), (3, 4), (3, 5), (6, 10), (7, 10)] {
        let (group, shares) = run::<V>(0, (t, n), &mut |_, _| ()).unwrap();
        assert!(shares.iter().all(|(_, key)| *key == group.key()));
        let parts: Vec<_> = shares.iter().map(|(share, _)| (share.id(), share.sign(b"message"))).collect();
        let first = group.recover(b"message", &parts[..t]).unwrap();
        assert_eq!(group.recover(b"message", &parts[n - t..]), Ok(first.clone()));
        assert!(blst_verifies(&[&group.key()], b"message", &first));
        assert_eq!(group.recover(b"message", &parts[..t - 1]), Err(Error::Threshold));
        let mut bad = parts[n - t..].to_vec();
        bad[t - 1].1 = shares[n - 1].0.sign(b"another");
        assert_eq!(group.recover(b"message", &bad), Err(Error::Cheater(n as u16)));
    }
}

#[test]
fn the_key_signs() {
    signs::<MinSig>();
    signs::<MinPk>();
}

#[test]
fn messages_have_their_lengths() {
    let lengths = |at| seen(0, at).iter().map(Vec::len).collect::<Vec<_>>();
    assert_eq!(lengths(At::Dealings), [COMMITMENT + 32 * (N - 1); T]);
    assert_eq!(lengths(At::Answers), [128, 128, 128, 192, 192]);
    assert_eq!(lengths(At::Logs), [LOG; T]);
}

#[test]
fn false_dealings_name_their_dealer() {
    assert_eq!(changed(At::Dealings, |_| ()), Ok(()));
    assert_eq!(changed(At::Dealings, |all| all.truncate(T - 1)), Err(Error::Malformed));
    assert_eq!(changed(At::Dealings, |all| all.push(all[0].clone())), Err(Error::Malformed));
    for d in 0..T {
        let id = Err(Error::Cheater(d as u16 + 1));
        assert_eq!(changed(At::Dealings, |all| all[d].truncate(COMMITMENT)), id);
        assert_eq!(changed(At::Dealings, |all| all[d].push(0)), id);
        // The count, the sign of each point, and each share.
        assert_eq!(changed(At::Dealings, |all| all[d][0] ^= 1), id);
        for k in 0..T {
            assert_eq!(changed(At::Dealings, |all| all[d][1 + 48 * k] ^= 0x20), id);
        }
        for j in 0..N - 1 {
            assert_eq!(changed(At::Dealings, |all| all[d][COMMITMENT + 32 * j + 31] ^= 1), id);
            assert_eq!(changed(At::Dealings, |all| all[d][COMMITMENT + 32 * j] ^= 0x80), id);
        }
    }
    // A dealing under another dealer's name, and one from another ceremony of the same parties.
    assert_eq!(changed(At::Dealings, |all| all[2] = all[1].clone()), Err(Error::Cheater(3)));
    let other = seen(1, At::Dealings);
    assert_eq!(changed(At::Dealings, |all| all[1] = other[1].clone()), Err(Error::Cheater(2)));
}

#[test]
fn a_party_takes_all_dealings_in_order() {
    for j in 0..N {
        assert_eq!(changed(At::Shares, |all| all[j].truncate(COMMITMENT + 32)), Err(Error::Malformed));
        assert_eq!(changed(At::Shares, |all| all[j].push(0)), Err(Error::Malformed));
    }
    assert_eq!(changed(At::Shares, |all| all[4].rotate_left(COMMITMENT + 32)), Err(Error::Cheater(1)));
    assert_eq!(changed(At::Shares, |all| all.swap(3, 4)), Err(Error::Cheater(1)));
}

#[test]
fn a_dealer_sends_no_log_without_each_acknowledgement() {
    assert_eq!(changed(At::Answers, |all| all.truncate(N - 1)), Err(Error::Malformed));
    assert_eq!(changed(At::Answers, |all| all.push(all[4].clone())), Err(Error::Malformed));
    for j in 0..N {
        let id = Err(Error::Cheater(j as u16 + 1));
        assert_eq!(changed(At::Answers, |all| all[j].truncate(64)), id);
        assert_eq!(changed(At::Answers, |all| all[j].rotate_left(64)), id);
        for half in [0, 32] {
            assert_eq!(changed(At::Answers, |all| all[j][half] ^= 1), id);
        }
    }
    for d in 0..T {
        assert_eq!(changed(At::Gathered, |all| all[d].truncate(64 * (N - 2))), Err(Error::Malformed));
        assert_eq!(changed(At::Gathered, |all| all[d].extend([0; 64])), Err(Error::Malformed));
        assert_eq!(changed(At::Gathered, |all| all[d][64 * (N - 1) - 1] ^= 1), Err(Error::Cheater(5)));
    }
}

#[test]
fn an_empty_message_names_nobody() {
    for (at, senders) in [(At::Dealings, T), (At::Answers, N), (At::Logs, T)] {
        for i in 0..senders {
            assert_eq!(changed(at, |all| all[i].clear()), Err(Error::Malformed));
            assert_eq!(changed(at, |all| all[i].truncate(1)), Err(Error::Cheater(i as u16 + 1)));
        }
    }
}

#[test]
fn the_coordinator_routes_no_surplus_message() {
    let session = Session::<MinPk>::new(0, T as u16, &hosts(N).1).unwrap();
    let (mut dealings, mut answers) = (seen(0, At::Dealings), seen(0, At::Answers));
    assert!(keygen::route_dealings(&session, &dealings).is_ok());
    assert!(keygen::route_answers(&session, &answers).is_ok());
    dealings.push(dealings[0].clone());
    answers.push(answers[N - 1].clone());
    assert_eq!(keygen::route_dealings(&session, &dealings), Err(Error::Malformed));
    assert_eq!(keygen::route_answers(&session, &answers), Err(Error::Malformed));
}

#[test]
fn only_a_dealer_logs_and_only_once() {
    let (keys, public) = hosts(3);
    let session = Session::<MinPk>::new(0, 2, &public).unwrap();
    let (states, dealings): (Vec<_>, Vec<_>) =
        keys.iter().map(|key| keygen::start(&session, key, &[7; 32]).unwrap()).unzip();
    let shares = keygen::route_dealings(&session, &dealings[..2]).unwrap();
    let (mut parties, answers): (Vec<_>, Vec<_>) =
        states.into_iter().zip(&shares).map(|(state, m)| state.acknowledge(m).unwrap()).unzip();
    let gathered = keygen::route_answers(&session, &answers).unwrap();
    assert_eq!(parties[2].log(&gathered[0]), Err(Error::Malformed));
    // A false copy leaves the dealer able to take a true one.
    assert_eq!(parties[0].log(&gathered[1]), Err(Error::Cheater(2)));
    assert!(parties[0].log(&gathered[0]).is_ok());
    assert_eq!(parties[0].log(&gathered[0]), Err(Error::Malformed));
}

#[test]
fn false_logs_are_refused_by_coordinator_and_parties() {
    let other = seen(1, At::Logs);
    for d in 0..T {
        let id = Err(Error::Cheater(d as u16 + 1));
        assert_eq!(changed(At::Logs, |all| all[d].truncate(LOG - 1)), id);
        assert_eq!(changed(At::Logs, |all| all[d] = other[d].clone()), id);
        // The dealer's key, a point, the tag, a party's key, an acknowledgement and the signature.
        for at in [0, 33, 32 + COMMITMENT, 40 + COMMITMENT, LOG - 65, LOG - 1] {
            assert_eq!(changed(At::Logs, |all| all[d][at] ^= 0x20), id);
            assert_eq!(changed(At::Delivered, |all| all[4][LOG * d + at] ^= 0x20), id);
        }
    }
    assert_eq!(changed(At::Logs, |all| all.truncate(T - 1)), Err(Error::Malformed));
    assert_eq!(changed(At::Logs, |all| *all = vec![vec![0]]), Err(Error::Malformed));
    assert_eq!(changed(At::Logs, |all| all.push(all[0].clone())), Err(Error::Malformed));
    assert_eq!(changed(At::Logs, |all| all[1] = all[0].clone()), Err(Error::Cheater(2)));
    assert_eq!(changed(At::Delivered, |all| all[0].truncate(LOG * (T - 1))), Err(Error::Malformed));
    assert_eq!(changed(At::Delivered, |all| all[0].push(0)), Err(Error::Malformed));
    assert_eq!(changed(At::Delivered, |all| all[0].rotate_left(LOG)), Err(Error::Cheater(1)));
}

#[test]
fn logs_hold_for_one_list_of_keys_alone() {
    for n in [4, 5] {
        let (mut logs, mut listed) = (Vec::new(), hosts(n).1);
        run::<MinPk>(0, (T, n), &mut |at, all| logs.extend(all.iter().filter(|_| at == At::Logs).cloned()))
            .unwrap();
        let check = |listed: &[[u8; 64]]| {
            let session = Session::<MinPk>::new(0, T as u16, listed).unwrap();
            keygen::group(&session, &logs, &[0; 32]).map(|_| ())
        };
        assert_eq!(check(&listed), Ok(()));
        // The last party keeps its signing key and names another key for pads.
        listed[n - 1][32..].copy_from_slice(&HostKey::new(&[9; 32]).public()[32..]);
        assert_eq!(check(&listed), Err(Error::Cheater(1)));
    }
}

#[test]
fn a_dealing_follows_seed_party_and_ceremony() {
    let (keys, public) = hosts(N);
    let point = |number, party: usize, seed| {
        let session = Session::<MinPk>::new(number, 3, &public).unwrap();
        keygen::start(&session, &keys[party], &[seed; 32]).unwrap().1[..49].to_vec()
    };
    assert_eq!(point(0, 0, 7), point(0, 0, 7));
    assert!([point(0, 0, 8), point(0, 1, 7), point(1, 0, 7)].iter().all(|other| *other != point(0, 0, 7)));
}

#[test]
fn bad_parameters_and_host_keys_are_refused() {
    let open = |t, hosts: &[[u8; 64]]| Session::<MinPk>::new(0, t, hosts).map(|_| ());
    let (keys, public) = hosts(10);
    for t in 0..12 {
        assert_eq!(open(t, &public), if t == 6 || t == 7 { Ok(()) } else { Err(Error::Threshold) });
    }
    assert_eq!(open(1, &public[..1]), Err(Error::Threshold));
    assert_eq!([open(0, &[]), open(2, &[])], [Err(Error::Threshold); 2]);
    let with = |change: &dyn Fn(&mut Vec<[u8; 64]>)| {
        let mut changed = public[..3].to_vec();
        change(&mut changed);
        open(2, &changed)
    };
    assert_eq!(with(&|_| ()), Ok(()));
    // Keys out of order, either key twice, no point, and the identity as a key for pads.
    assert_eq!(with(&|all| all.swap(1, 2)), Err(Error::Malformed));
    assert_eq!(with(&|all| all[1][..32].copy_from_slice(&public[0][..32])), Err(Error::Malformed));
    assert_eq!(with(&|all| all[2][32..].copy_from_slice(&public[0][32..])), Err(Error::Malformed));
    let small = |first: u8| [&[first][..], &[0; 31]].concat();
    assert_eq!(with(&|all| all[0][..32].copy_from_slice(&small(2))), Err(Error::Malformed));
    assert_eq!(with(&|all| all[0][32..].copy_from_slice(&small(1))), Err(Error::Malformed));
    // A party whose keys are not in the list, or only one of them.
    let session = Session::<MinPk>::new(0, 2, &public[..3]).unwrap();
    assert!(keygen::start(&session, &keys[2], &[0; 32]).is_ok());
    assert_eq!(keygen::start(&session, &keys[3], &[0; 32]).err(), Some(Error::Malformed));
    let mut half = public[..3].to_vec();
    half[2][32..].copy_from_slice(&public[3][32..]);
    let session = Session::<MinPk>::new(0, 2, &half).unwrap();
    assert_eq!(keygen::start(&session, &keys[2], &[0; 32]).err(), Some(Error::Malformed));
}
