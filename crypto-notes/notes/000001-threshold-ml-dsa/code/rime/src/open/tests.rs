//! Signers that deviate with knowledge of their own state, and a coordinator that shows signers different audits.
use super::*;
use crate::Group;
use crate::KeyGen;
use crate::Next;
use crate::Relay;
use crate::Suite;
use crate::judge::OpenSession;

/// A key of 2 of 3, with parties 1 and 2 as signers.
fn key() -> (Group, Vec<Signer>) {
    let seeds = [[1; 32], [2; 32], [3; 32]];
    let description =
        crate::describe(Suite::Open65, false, 2, b"test", &seeds.map(|s| crate::identity_key(&s).unwrap()));
    let mut relay = Relay::new(&description).unwrap();
    let (mut runs, mut messages): (Vec<_>, Vec<_>) =
        seeds.iter().map(|s| KeyGen::start(s, &description, &[9; 32]).unwrap()).unzip();
    while !runs.is_empty() {
        let replies = relay.round(&messages).unwrap();
        messages.clear();
        for (run, reply) in core::mem::take(&mut runs).into_iter().zip(replies) {
            match run.reply(&reply).unwrap() {
                Next::Round(run, message) => (runs.push(*run), messages.push(message)).0,
                Next::Certified(message) => messages.push(message),
            }
        }
    }
    let data = relay.finish(&messages).unwrap();
    let signers = seeds[..2].iter().map(|s| Signer::recover(s, &description, &data).unwrap()).collect();
    (crate::group(&description, &data).unwrap(), signers)
}

/// Session number x up to its Reveal requests. Party 2 may change its offer, and then its state and its message.
fn commit_with(
    g: &Group,
    signers: &[Signer],
    x: u8,
    offer: impl Fn(&mut OpenOffer),
    change: impl Fn(&mut OpenCommitted, &mut Vec<u8>),
) -> (OpenSession, Vec<OpenCommitted>, Vec<Vec<u8>>) {
    let (mut offers, handles): (Vec<_>, Vec<_>) =
        signers.iter().map(|p| p.open_offer(&[x; 48]).unwrap()).unzip();
    offer(&mut offers[1]);
    let (mut session, requests) = OpenSession::begin(g, 3, &handles, &[[x; 32], [!x; 32]]).unwrap();
    let (mut states, mut values) = (Vec::new(), Vec::new());
    for ((p, offer), request) in signers.iter().zip(offers).zip(requests) {
        let (state, _, value) = p.open_commit(offer, &request, &[!x; 48]).unwrap();
        states.push(state);
        values.push(value);
    }
    change(&mut states[1], &mut values[1]);
    session.committed(g, &values).unwrap();
    let requests = session.reveal(g, b"", b"message", &[x; 32]).unwrap();
    (session, states, requests)
}
fn commit(g: &Group, signers: &[Signer], x: u8) -> (OpenSession, Vec<OpenCommitted>, Vec<Vec<u8>>) {
    commit_with(g, signers, x, |_| (), |_, _| ())
}
fn reveal(
    signers: &[Signer],
    states: Vec<OpenCommitted>,
    requests: &[Vec<u8>],
) -> (Vec<OpenRevealed>, Vec<Vec<u8>>) {
    let step = |((p, state), request): ((&Signer, OpenCommitted), &Vec<u8>)| {
        let q = p.read_open_reveal(state, request).unwrap();
        p.open_reveal(q, p.group().gid(), 3, b"", b"message").unwrap()
    };
    signers.iter().zip(states).zip(requests).map(step).unzip()
}

/// What party 2 knows of a live attempt: its honest outcome, the bytes that go with it, the seed of its coin, and
/// whether the coin lies below the forcing level.
struct Attempt {
    code: u8,
    given: Vec<u8>,
    cs: Vec<u8>,
    forced: bool,
}
/// Runs session x, in which party 2 may change its outcomes, and gives the judge's answer with its suspects.
fn judged(
    g: &Group,
    signers: &[Signer],
    x: u8,
    change: impl Fn(&mut [Attempt]),
) -> (Result<bool, Abort>, Parties) {
    let (mut session, states, requests) = commit(g, signers, x);
    let (mut states, values) = reveal(signers, states, &requests);
    let requests = session.revealed(g, &values).unwrap();
    let (second, first) = (states.pop().unwrap(), states.pop().unwrap());
    let coin = |&j: &usize| {
        let cs = second.c.seeds.0[j][48..96].to_vec();
        let u = audit::coin(g, 2, j, &audit::coin_seed(g, 2, j, &cs).0, &second.ssid);
        Attempt { code: 0, given: Vec::new(), cs, forced: u < g.row.places[1].forcing }
    };
    let mut attempts: Vec<Attempt> = second.live.iter().map(coin).collect();
    let honest = signers[1].open_sign(second, &requests[1]).unwrap();
    let mut r = Reader::new(Abort::Malformed);
    let codes = r.codes(&honest, 2, attempts.len()).unwrap();
    for (a, code) in attempts.iter_mut().zip(codes) {
        (a.code, a.given) = (code, r.take(&honest, [0, 3200, 48, 0][code as usize]).unwrap().to_vec());
    }
    change(&mut attempts);
    let mut value = pack::put_codes(&attempts.iter().map(|a| a.code).collect::<Vec<_>>(), 2);
    attempts.iter().for_each(|a| value.extend_from_slice(&a.given));
    let values = [signers[0].open_sign(first, &requests[0]).unwrap(), value];
    (session.signed(g, &values).map(|sig| sig.is_some()), session.suspects())
}
/// Turns the first response whose coin is forced, or free, into an excuse with the true seed.
fn excuse(attempts: &mut [Attempt], forced: bool) {
    let a = attempts.iter_mut().find(|a| a.code == 1 && a.forced == forced).expect("such a response");
    (a.code, a.given) = (2, a.cs.clone());
}

#[test]
fn an_excuse_needs_a_coin_at_the_forcing_level() {
    let (g, signers) = key();
    assert_eq!(judged(&g, &signers, 1, |_| ()).0, Ok(true));
    assert_eq!(judged(&g, &signers, 1, |a| excuse(a, true)).0, Err(Abort::Party(2)));
    assert!(judged(&g, &signers, 1, |a| excuse(a, false)).0.is_ok());
}

#[test]
fn honest_outcomes_follow_the_coins() {
    let (g, signers) = key();
    let seen = core::cell::Cell::new([0; 4]);
    for x in 1..9 {
        let count = |attempts: &mut [Attempt]| {
            for a in attempts {
                assert!(if a.forced { a.code != 2 } else { a.code != 3 });
                seen.update(|mut n| (n[a.code as usize] += 1, n).1);
            }
        };
        assert!(judged(&g, &signers, x, count).0.is_ok());
    }
    // Of 88 attempts, a signer of this rank responds to about 70 in 100, and excuses most of the others.
    let [_, responses, excuses, abstentions] = seen.get();
    assert!(responses > 45 && excuses > 10 && abstentions < excuses, "{:?}", seen.get());
}

#[test]
fn a_signer_that_abstains_is_a_suspect_and_not_convicted() {
    let (g, signers) = key();
    let abstain = |attempts: &mut [Attempt]| {
        attempts.iter_mut().filter(|a| a.code == 1).for_each(|a| (a.code, a.given) = (3, Vec::new()))
    };
    assert_eq!(judged(&g, &signers, 1, abstain), (Ok(false), 2));
    // An outcome of 0 at an attempt with a pick is no abstention.
    let idle = |attempts: &mut [Attempt]| {
        let a = attempts.iter_mut().find(|a| a.code == 1).unwrap();
        (a.code, a.given) = (0, Vec::new());
    };
    assert_eq!(judged(&g, &signers, 1, idle).0, Err(Abort::Party(2)));
}

/// Session 1, in which party 2's record of its own commitments changes after Reveal, which moves the residues of its
/// responses and nothing else. It gives the judge after Reveal, party 1's Sign value and party 2's reply.
fn drifted(change: impl Fn(&mut [Poly])) -> (Group, OpenSession, Vec<u8>, Result<Vec<u8>, Abort>) {
    let (g, signers) = key();
    let (mut session, states, requests) = commit(&g, &signers, 1);
    let (mut states, values) = reveal(&signers, states, &requests);
    let requests = session.revealed(&g, &values).unwrap();
    change(&mut states[1].c.highs.0);
    let reply = signers[1].open_sign(states.remove(1), &requests[1]);
    let first = signers[0].open_sign(states.remove(0), &requests[0]).unwrap();
    (g, session, first, reply)
}

#[test]
fn a_response_that_is_not_short_becomes_an_abstention() {
    let codes = |reply: Vec<u8>| Reader::new(Abort::Malformed).codes(&reply, 2, 11).unwrap();
    let honest = codes(drifted(|_| ()).3.unwrap());
    let wide = codes(drifted(|highs| highs.iter_mut().for_each(|p| p[255] ^= 32)).3.unwrap());
    assert!(honest.contains(&1));
    assert_eq!(wide, honest.iter().map(|&c| if c == 1 { 3 } else { c }).collect::<Vec<_>>());
}

#[test]
fn a_signer_whose_responses_fail_spread_aborts_and_is_a_suspect() {
    let (g, mut session, first, reply) =
        drifted(|highs| highs.as_flattened_mut().iter_mut().for_each(|x| *x ^= 2));
    assert_eq!(reply, Err(Abort::Nobody));
    session.silent(2);
    assert_eq!(session.signed(&g, &[first, Vec::new()]), Err(Abort::Nobody));
    assert_eq!(session.suspects(), 2);
}

#[test]
fn nobody_is_a_suspect_where_nobody_abstains() {
    let (g, signers) = key();
    assert_eq!(judged(&g, &signers, 1, |_| ()), (Ok(true), 0));
}

#[test]
fn silence_convicts_nobody_and_covers_no_other_signer() {
    // Empty bytes count as silence with no note, and a note on one signer does not excuse another.
    let (g, mut session, first, _) = drifted(|_| ());
    assert_eq!(session.signed(&g, &[first, Vec::new()]), Err(Abort::Nobody));
    assert_eq!(session.suspects(), 2);
    let (g, mut session, _, second) = drifted(|_| ());
    session.silent(2 + 4);
    assert_eq!(session.signed(&g, &[vec![0], second.unwrap()]), Err(Abort::Party(1)));
    let begin = |second| OpenSession::begin(&g, 3, &[vec![1; 64], second], &[[1; 32]; 2]).err();
    assert_eq!(
        [begin(vec![2; 64]), begin(vec![2]), begin(Vec::new())],
        [None, Some(Abort::Party(2)), Some(Abort::Nobody)]
    );
    // At Reveal, too.
    let (g, signers) = key();
    let (mut session, states, requests) = commit(&g, &signers, 1);
    let values = reveal(&signers, states, &requests).1;
    session.silent(1 + 4);
    assert_eq!(session.revealed(&g, &[Vec::new(), values[1].clone()]), Err(Abort::Nobody));
    assert_eq!(session.suspects(), 1);
}

#[test]
fn a_signer_refuses_if_another_saw_other_audits() {
    let (g, signers) = key();
    for split in [0, 1] {
        let (_, states, mut requests) = commit(&g, &signers, 1);
        // The last byte of aud selects no audit, so only the session identifier differs.
        requests[1][64 + 31] ^= split;
        let (mut states, values) = reveal(&signers, states, &requests);
        let request = [&requests[0][..64], &values[0][..48], &values[1][..48], &values[1][48 * 5..]].concat();
        let refusal = signers[0].open_sign(states.remove(0), &request).err();
        assert_eq!(refusal, if split == 1 { Some(Abort::Coordinator) } else { None });
    }
}

#[test]
fn the_coordinator_refuses_calls_out_of_turn() {
    let (g, signers) = key();
    let (mut session, states, requests) = commit(&g, &signers, 1);
    assert_eq!(session.reveal(&g, b"", b"another", &[2; 32]).err(), Some(Abort::Refused));
    assert_eq!(session.signed(&g, &requests).err(), Some(Abort::Refused));
    assert!(session.revealed(&g, &reveal(&signers, states, &requests).1).is_ok());
    for (set, fits) in [(3, true), (0, false), (1, false), (7, false), (9, false)] {
        assert_eq!(OpenSession::begin(&g, set, &[vec![0; 64], vec![0; 64]], &[[0; 32]; 2]).is_ok(), fits);
    }
}

/// The step at which the judge convicts party 2 in session 1: 2 for Reveal, 3 for Sign, or 0 for none.
fn convicted_at(
    offer: impl Fn(&Signer, &mut OpenOffer),
    change: impl Fn(&mut OpenCommitted, &mut Vec<u8>),
) -> u8 {
    let (g, signers) = key();
    let (mut session, states, requests) = commit_with(&g, &signers, 1, |o| offer(&signers[1], o), change);
    let (states, values) = reveal(&signers, states, &requests);
    let requests = match session.revealed(&g, &values) {
        Ok(requests) => requests,
        Err(abort) => return (assert_eq!(abort, Abort::Party(2)), 2).1,
    };
    let sign = |((p, state), request): ((&Signer, _), &Vec<u8>)| p.open_sign(state, request).unwrap();
    let values: Vec<_> = signers.iter().zip(states).zip(&requests).map(sign).collect();
    session.signed(&g, &values).map_or_else(|abort| (assert_eq!(abort, Abort::Party(2)), 3).1, |_| 0)
}
/// Moves the first count commitments of each live attempt by size towards the middle, in the message alone, as a
/// signer does that escapes the audits.
fn shifted(count: usize, size: i32) -> u8 {
    let change = |state: &mut OpenCommitted, value: &mut Vec<u8>| {
        let (len, mut packed) = (192 * 11 * 15, Vec::new());
        let mut sw = pack::take(&value[64..64 + len], 11, 6 * 15);
        // With aud of ones, the audits take the nonces 1 to 4.
        for j in audit::others(15, &[1, 2, 3, 4]) {
            for p in 1536 * j..1536 * j + count {
                let up = state.highs.0[p / 256][p % 256] < 512;
                sw[p / 256][p % 256] += if up { size } else { 2048 - size };
            }
        }
        pack::put(&mut packed, &sw, 11);
        value[64..64 + len].copy_from_slice(&packed);
    };
    convicted_at(|_, _| (), change)
}

#[test]
fn the_audits_of_the_tests_are_those_named() {
    let (g, _) = key();
    assert_eq!(audit::others(15, &audit::live(&g, &[1; 32])), [1, 2, 3, 4]);
}

#[test]
fn commitments_that_escape_the_audits_meet_the_other_tests() {
    assert_eq!(shifted(1, 1), 0, "one small move passes");
    assert_eq!(shifted(1, 1024), 2, "a value of 1,024 or more");
    assert_eq!(shifted(1, 16), 3, "a residue that is not short");
    assert_eq!(shifted(1536, 1), 3, "short residues that spread too far");
}

#[test]
fn seeds_must_be_those_of_the_list_and_of_cm() {
    let swap = |p: &Signer, o: &mut OpenOffer| o.seeds = p.open_offer(&[7; 48]).unwrap().0.seeds;
    assert_eq!(convicted_at(swap, |_, _| ()), 2);
    assert_eq!(
        convicted_at(|_, _| (), |state, value| (state.cm[0], value[0]) = (!state.cm[0], !value[0])),
        2
    );
    assert_eq!(convicted_at(|_, _| (), |_, _| ()), 0);
}

#[test]
fn an_excuse_needs_the_seed_of_the_list() {
    let (g, signers) = key();
    // Some of these seeds give a coin above the level, so the digest alone refuses them.
    for x in 0..8 {
        let other =
            |attempts: &mut [Attempt]| attempts.iter_mut().find(|a| a.code == 2).unwrap().given[0] ^= 1 << x;
        assert_eq!(judged(&g, &signers, 1, other).0, Err(Abort::Party(2)));
    }
}

#[test]
fn commit_takes_its_own_handle_alone() {
    let (_, signers) = key();
    for wrong in [0, 1] {
        let (offer, mut request) = signers[0].open_offer(&[1; 48]).unwrap();
        request[63] ^= wrong;
        request.extend([[5; 32].as_slice(), &[3, 0]].concat());
        let refusal = signers[0].open_commit(offer, &request, &[2; 48]).err();
        assert_eq!(refusal, if wrong == 1 { Some(Abort::Refused) } else { None });
    }
}

#[test]
fn two_signers_need_one_round_trip() {
    let (g, signers) = key();
    for (own, peer, wrong) in [(0, 1, 0), (1, 0, 0), (0, 1, 1)] {
        let (mut session, mut states, requests) = commit(&g, &signers, 1);
        let (far, near) = (states.remove(peer), states.remove(0));
        let q = signers[own].read_open_reveal(near, &requests[own]).unwrap();
        let (near, early) =
            signers[own].open_reveal(q, signers[own].group().gid(), 3, b"", b"message").unwrap();
        let mut request = session.pair_request(&g, own as u16 + 1, &requests[peer], &early).unwrap();
        *request.last_mut().unwrap() ^= wrong;
        let (q, other) = signers[peer].read_open_pair(far, &request).unwrap();
        let reply =
            signers[peer].open_reveal_and_sign(q, signers[peer].group().gid(), 3, b"", b"message", &other);
        if wrong == 1 {
            assert_eq!(reply.err(), Some(Abort::Coordinator));
            continue;
        }
        let reply = reply.unwrap();
        assert_eq!(OpenSession::split_reply(2, &reply[..4866]), Err(Abort::Party(2)));
        let (revealed, signed) = OpenSession::split_reply(2, &reply).unwrap();
        let order =
            |near: Vec<u8>, far: &[u8]| if own == 0 { [near, far.to_vec()] } else { [far.to_vec(), near] };
        let requests = session.revealed(&g, &order(early, &revealed)).unwrap();
        let mine = signers[own].open_sign(near, &requests[own]).unwrap();
        assert!(session.signed(&g, &order(mine, &signed)).unwrap().is_some());
    }
}

#[test]
fn the_open_form_has_no_bound_sessions() {
    let keys = [[1; 32], [2; 32], [3; 32]].map(|s| crate::identity_key(&s).unwrap());
    assert!(Relay::new(&crate::describe(Suite::Open65, false, 2, b"", &keys)).is_ok());
    assert!(Relay::new(&crate::describe(Suite::Open65, true, 2, b"", &keys)).is_err());
}
