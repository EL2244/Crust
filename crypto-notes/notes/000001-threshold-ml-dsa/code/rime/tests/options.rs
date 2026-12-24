//! The options that bits of the suite's byte fix for the life of a key.
#[allow(dead_code)]
mod common;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use rime::{Abort, Group, Options, Relay, Revealed, Session, Signer, Suite};

const PLAIN: Options = Options { bound: false, wanted: false, attempts: 0 };

/// Whether a description of t of n parties under these options is taken.
fn taken(suite: Suite, options: Options, t: u8, n: u8) -> Result<(), Abort> {
    let keys: Vec<Vec<u8>> = (0..n).map(|i| rime::identity_key(&[i; 32]).unwrap()).collect();
    Relay::new(&rime::describe_with(suite, options, t, b"options", &keys)).map(|_| ())
}

#[test]
fn fewer_attempts_lie_above_t_and_within_the_row() {
    // The row of 2 of 3 has 14 attempts in the masked form and 6 with accept bits first.
    for (suite, most) in [(Suite::Masked65, 14), (Suite::Flags65, 6)] {
        let with = |attempts| taken(suite, Options { attempts, ..PLAIN }, 2, 3);
        assert_eq!([with(3), with(most)], [Ok(()), Ok(())]);
        assert_eq!([with(2), with(most + 1)], [Err(Abort::Malformed), Err(Abort::Malformed)]);
    }
}

#[test]
fn options_serve_the_masked_and_flags_forms_alone() {
    let all = [Options { bound: true, ..PLAIN }, Options { attempts: 3, ..PLAIN }];
    for options in all {
        assert_eq!(taken(Suite::Masked87, options, 2, 3), Ok(()));
        assert_eq!(taken(Suite::Seeded65, options, 2, 3), Ok(()));
        for suite in [Suite::Open65, Suite::Stamped87, Suite::Plain87] {
            assert_eq!(taken(suite, PLAIN, 2, 3), Ok(()));
            assert_eq!(taken(suite, options, 2, 3), Err(Abort::Malformed));
        }
    }
}

/// The bytes that the busiest party sends ahead of the message in one session.
fn committed(suite: Suite, attempts: u16) -> u64 {
    let (mut meter, seeds) = (Meter::new(3), Seeds::Fixed("fewer"));
    let (data, mut parties) =
        common::keygen_with(&mut meter, suite, Options { attempts, ..PLAIN }, 2, 3, seeds).unwrap();
    common::sign(&mut meter, &data, &mut parties, &[0, 2], 2, seeds).unwrap();
    let offline = meter.of(Phase::Offline);
    (offline.sent[0] - 64) / (offline.begun - 1)
}

#[test]
fn small_sessions_sign_with_the_attempts_that_the_description_names() {
    assert_eq!(
        [committed(Suite::Masked65, 0), committed(Suite::Masked65, 4)],
        [128 + 1920 * 14, 128 + 1920 * 4]
    );
    assert_eq!(
        [committed(Suite::Flags65, 0), committed(Suite::Flags65, 3)],
        [128 + 1920 * 6, 128 + 1920 * 3]
    );
}

const WANTED: Options = Options { wanted: true, ..PLAIN };

#[test]
fn wanted_attempts_serve_three_masked_signers_or_more() {
    for suite in [Suite::Masked65, Suite::Masked87, Suite::Gaussian65, Suite::Gaussian87] {
        assert_eq!([taken(suite, WANTED, 3, 3), taken(suite, PLAIN, 2, 3)], [Ok(()), Ok(())]);
        assert_eq!(taken(suite, WANTED, 2, 3), Err(Abort::Malformed));
    }
    for suite in [Suite::Flags65, Suite::Open65, Suite::Stamped87, Suite::Plain87] {
        assert_eq!([taken(suite, PLAIN, 3, 3), taken(suite, WANTED, 3, 3)], [Ok(()), Err(Abort::Malformed)]);
    }
}

#[test]
fn remote_signers_send_fewer_responses_in_the_same_rounds() {
    let seeds = Seeds::Fixed("first");
    let online = |options: Options| {
        let mut meter = Meter::new(3);
        let (data, mut parties) =
            common::keygen_with(&mut meter, Suite::Masked65, options, 3, 3, seeds).unwrap();
        if options.wanted {
            common::first::sign(&mut meter, &data, &parties, &[0, 1, 2], 6, seeds).unwrap();
        } else {
            common::sign(&mut meter, &data, &mut parties, &[0, 1, 2], 6, seeds).unwrap();
        }
        let tally = meter.of(Phase::Online);
        assert_eq!((tally.begun, tally.rounds), (6, 12), "no session repeats");
        (tally.sent[1] + tally.sent[2]) / tally.begun
    };
    // The row's M is 1.75.
    for bound in [false, true] {
        assert!(10 * online(Options { bound, ..WANTED }) < 7 * online(Options { bound, ..PLAIN }));
    }
}

/// A key of 3 of 3 with 31 attempts, and a session of its parties up to their Reveal values.
fn revealed(g: &Group, p: &[&Signer]) -> (Session, Vec<Revealed>, Vec<Vec<u8>>) {
    let (offers, handles): (Vec<_>, Vec<_>) = p.iter().map(|x| x.offer(&[x.party() as u8; 48])).unzip();
    let (mut s, requests) = Session::begin(g, 0b111, &handles, &[[7; 32]; 3]).unwrap();
    let each = p.iter().zip(offers).zip(&requests).map(|((x, o), b)| x.commit(o, b, &[9; 48]).unwrap());
    let (committed, values): (Vec<_>, Vec<_>) = each.map(|(c, _, value)| (c, value)).unzip();
    s.committed(g, &values).unwrap();
    let requests = s.reveal(b"", b"wanted").unwrap();
    let each = p.iter().zip(committed).zip(&requests);
    let (states, values) = each
        .map(|((x, c), b)| {
            x.reveal(x.read_reveal(c, b).unwrap(), x.group().gid(), 0b111, b"", b"wanted").unwrap()
        })
        .unzip();
    (s, states, values)
}

fn key(options: Options) -> (Group, Vec<common::Party>) {
    let seeds = Seeds::Fixed("wanted");
    let (data, parties) =
        common::keygen_with(&mut Meter::new(3), Suite::Masked65, options, 3, 3, seeds).unwrap();
    (rime::group(&parties[0].description, &data).unwrap(), parties)
}

fn signers(parties: &[common::Party]) -> Vec<&Signer> {
    parties.iter().map(|p| p.signer.as_ref().unwrap()).collect()
}

#[test]
fn a_signer_answers_wanted_attempts_alone_and_tests_the_list() {
    let (g, parties) = key(WANTED);
    let p = signers(&parties);
    // The Sign value of party 2 on a request whose list of 31 bits is replaced.
    let value = |list: &[u8]| {
        let (mut s, mut states, values) = revealed(&g, &p);
        let request = s.revealed_first(&g, &values, 2).unwrap();
        let request = [&request[..request.len() - 4], list].concat();
        p[1].sign_wanted(states.remove(1), &request).map(|x| x.0)
    };
    let all = value(&[0xff, 0xff, 0xff, 0x7f]).unwrap();
    let some = value(&[0xff, 0, 0, 0]).unwrap();
    let answered = 3680 * all[0].count_ones() as usize;
    assert!(all[0] != 0 && all[1..4] != [0; 3] && some[..4] == [all[0], 0, 0, 0]);
    // The responses to the wanted attempts are those of the whole reply.
    assert_eq!(some[4..], all[4..4 + answered]);
    assert_eq!(value(&[0; 4]), Ok(vec![0; 4]));
    assert_eq!(value(&[0xff; 4]), Err(Abort::Malformed));
    assert_eq!(p[1].sign_wanted(revealed(&g, &p).1.remove(1), &[0; 3]).err(), Some(Abort::Malformed));
    assert_eq!(value(&[0xff, 0xff, 0x7f]), Err(Abort::Malformed));
    assert_eq!(value(&[0xff, 0xff, 0xff, 0x7f, 0]), Err(Abort::Malformed));
}

#[test]
fn the_calls_of_the_option_serve_its_keys_alone() {
    for options in [PLAIN, WANTED] {
        let (g, parties) = key(options);
        let p = signers(&parties);
        let refused = |with: bool| if with == options.wanted { None } else { Some(Abort::Refused) };
        let (mut s, _, values) = revealed(&g, &p);
        assert_eq!(s.revealed_first(&g, &values, 1).err(), refused(true));
        let (mut s, mut states, values) = revealed(&g, &p);
        assert_eq!(s.revealed(&g, &values).err(), refused(false));
        // A Sign request with no list, for the first party.
        let body = [p[0].offer(&[1; 48]).1, values.concat()].concat();
        assert_eq!(p[0].sign(states.remove(0), &body).err(), refused(false));
        let request = [&body[..], &[1, 0, 0, 0]].concat();
        assert_eq!(p[0].sign_wanted(revealed(&g, &p).1.remove(0), &request).err(), refused(true));
    }
}

#[test]
fn the_coordinator_names_a_signer_that_answers_an_unwanted_attempt() {
    let (g, parties) = key(WANTED);
    let p = signers(&parties);
    let run = |all_wanted: bool| {
        let (mut s, mut states, values) = revealed(&g, &p);
        assert_eq!(s.revealed_first(&g, &values, 4).err(), Some(Abort::Refused));
        let request = s.revealed_first(&g, &values, 2).unwrap();
        let (second, picks) = p[1].sign_wanted(states.remove(1), &request).unwrap();
        assert_eq!(s.signed(&g, &values).err(), Some(Abort::Refused));
        let mut requests = s.follow(&g, &second, picks).unwrap().unwrap();
        if all_wanted {
            let at = requests[1].len() - 4;
            requests[1][at..].copy_from_slice(&[0xff, 0xff, 0xff, 0x7f]);
        }
        let third = p[2].sign_wanted(states.remove(1), &requests[1]).unwrap().0;
        let first = p[0].sign_wanted(states.remove(0), &requests[0]).unwrap().0;
        s.signed(&g, &[first, second, third]).map(|sig| sig.is_some())
    };
    assert_eq!([run(false), run(true)], [Ok(true), Err(Abort::Party(3))]);
}

#[test]
fn a_session_ends_where_the_local_signer_accepts_nothing_and_takes_no_picks_of_another_key() {
    let (g, parties) = key(WANTED);
    let (other, strangers) = key(Options { attempts: 9, ..WANTED });
    let picks = |g: &Group, p: &[&Signer]| {
        let (mut s, mut states, values) = revealed(g, p);
        let request = s.revealed_first(g, &values, 1).unwrap();
        (s, p[0].sign_wanted(states.remove(0), &request).unwrap().1)
    };
    let (mut s, own) = picks(&g, &signers(&parties));
    assert_eq!(s.follow(&g, &[0; 4], picks(&other, &signers(&strangers)).1).err(), Some(Abort::Refused));
    assert_eq!(s.follow(&g, &[0; 4], own), Ok(None));
    assert_eq!(s.follow(&g, &[0; 4], picks(&g, &signers(&parties)).1).err(), Some(Abort::Refused));
    let (mut s, own) = picks(&g, &signers(&parties));
    assert_eq!(s.follow(&g, &[0, 0, 0, 0x80], own).err(), Some(Abort::Party(1)));
}
