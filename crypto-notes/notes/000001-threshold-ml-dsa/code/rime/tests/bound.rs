//! Bound sessions. A copy of a party's state that a coordinator replays under a second message keeps its seed under the
//! gate of the honest co-signer, gets no tag from it, and refuses to answer. A copy of a dealer on a side branch of key
//! generation keeps its images closed. Each control runs the same play where sessions are not bound.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use harness::stock;
use rime::{Abort, Group, KeyGen, Next, Relay, Session, Signer, Suite};

/// The Commit values, the Reveal values and the Sign requests of a session, by member.
struct Values {
    commits: Vec<Vec<u8>>,
    reveals: Vec<Vec<u8>>,
    signs: Vec<Vec<u8>>,
}

/// A key of 2 of 3, with its group and its three parties.
fn keys(bound: bool) -> (Group, Vec<common::Party>) {
    let seeds = Seeds::Fixed("bound");
    let (data, parties) = common::keygen(&mut Meter::new(3), Suite::Masked65, bound, 2, 3, seeds).unwrap();
    (rime::group(&parties[0].description, &data).unwrap(), parties)
}

/// A session of parties 1 and 2, its Commit requests and both offers. Party 1's handle comes from fixed
/// bytes, as a copy of its state would give it, and the coordinator gives it a fixed salt.
fn first_round(g: &Group, p: [&Signer; 2], n: u64) -> (Session, Vec<Vec<u8>>, rime::Offer, rime::Offer) {
    let seeds = Seeds::Fixed("bound");
    let (o1, h1) = p[0].offer(&[1; 48]);
    let (o2, h2) = p[1].offer(&seeds.get("handle", 2, n));
    let (s, requests) = Session::begin(g, 0b011, &[h1, h2], &[[5; 32], seeds.get("salt", 2, n)]).unwrap();
    (s, requests, o1, o2)
}

/// A whole session on a message, from the copy of party 1 and a fresh party 2. It gives what the coordinator saw.
fn honest(g: &Group, p: [&Signer; 2], msg: &[u8]) -> Result<Values, Abort> {
    let (mut s, requests, o1, o2) = first_round(g, p, 0);
    let (c1, _, v1) = p[0].commit(o1, &requests[0], &[2; 48])?;
    let (c2, _, v2) = p[1].commit(o2, &requests[1], &Seeds::Fixed("bound").get("next", 2, 0))?;
    let commits = vec![v1.clone(), v2.clone()];
    s.committed(g, &[v1, v2])?;
    let reveals = s.reveal(b"", msg)?;
    let (r1, x1) = p[0].reveal(p[0].read_reveal(c1, &reveals[0])?, p[0].group().gid(), 0b011, b"", msg)?;
    let (r2, x2) = p[1].reveal(p[1].read_reveal(c2, &reveals[1])?, p[1].group().gid(), 0b011, b"", msg)?;
    let signs = s.revealed(g, &[x1.clone(), x2.clone()])?;
    p[0].sign(r1, &signs[0])?;
    p[1].sign(r2, &signs[1])?;
    Ok(Values { commits, reveals: vec![x1, x2], signs })
}

/// A second session in which the coordinator replays the copy of party 1 under another message. Party 2 binds one
/// session alone, so the coordinator has only its values of the first. It gives the copy's Reveal value, the verdict of
/// an honest coordinator on it, and the copy's reply to the Sign request of the first session.
fn replayed(g: &Group, p: [&Signer; 2], first: &Values) -> (Vec<u8>, Option<Abort>, Option<Abort>) {
    let (mut s, requests, o1, _) = first_round(g, p, 0);
    let (c1, _, v1) = p[0].commit(o1, &requests[0], &[2; 48]).unwrap();
    s.committed(g, &[v1, first.commits[1].clone()]).unwrap();
    let reveals = s.reveal(b"", b"second").unwrap();
    let (r1, x1) = p[0]
        .reveal(p[0].read_reveal(c1, &reveals[0]).unwrap(), p[0].group().gid(), 0b011, b"", b"second")
        .unwrap();
    let opened = s.revealed(g, &[x1.clone(), first.reveals[1].clone()]).err();
    (x1, opened, p[0].sign(r1, &first.signs[0]).err())
}

#[test]
fn a_replayed_copy_opens_and_answers_twice_where_sessions_are_not_bound() {
    let (g, parties) = keys(false);
    let p = [parties[0].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap()];
    let first = honest(&g, p, b"first").unwrap();
    // The copy answers a second message on the same nonces: the danger that bound sessions close.
    assert_eq!(replayed(&g, p, &first), (first.signs[0][64..112].to_vec(), None, None));
}

#[test]
fn a_replayed_copy_stays_closed_and_refuses_where_sessions_are_bound() {
    let (g, parties) = keys(true);
    let p = [parties[0].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap()];
    let first = honest(&g, p, b"first").unwrap();
    let less_gate = |x: &[u8]| -> Vec<u8> { (0..48).map(|a| x[a] ^ first.reveals[1][80 + a]).collect() };
    let (value, opened, signed) = replayed(&g, p, &first);
    let seed = &first.signs[0][64..112];
    // Party 2's gate opens the seed of party 1 in the session that both bound, and in no other.
    assert_eq!(less_gate(&first.reveals[0]), seed);
    assert!(first.reveals[0][..48] != *seed && value[..48] != *seed && less_gate(&value) != seed);
    assert_eq!((opened, signed), (Some(Abort::Nobody), Some(Abort::Nobody)));
}

/// The last message of a process of party i that starts on fixed bytes, as a copy would, and takes these replies.
fn process(d: &[u8], i: usize, replies: &[&Vec<Vec<u8>>]) -> Vec<u8> {
    let (mut run, mut message) = KeyGen::start(&[i as u8; 32], d, &[9; 32]).unwrap();
    for r in replies {
        match run.reply(&r[i - 1]).unwrap() {
            Next::Round(next, m) => (run, message) = (*next, m),
            Next::Certified(m) => return m,
        }
    }
    message
}

/// Key generation at 3 of 4 splits after round 3. Party 4 goes on in a branch where an identifier of party 2 differs,
/// if split is set, and a copy of dealer 1 meets parties 2 and 3 on the other. It gives the verdict on round 4 there.
fn side_branch(bound: bool, split: bool) -> Option<Abort> {
    let keys: Vec<_> = (1..=4).map(|i| rime::identity_key(&[i; 32]).unwrap()).collect();
    let d = rime::describe(Suite::Masked65, bound, 3, b"side", &keys);
    let all = |seen: &[&Vec<Vec<u8>>]| (1..=4).map(|i| process(&d, i, seen)).collect::<Vec<_>>();
    let (mut side, mut other) = (Relay::new(&d).unwrap(), Relay::new(&d).unwrap());
    let mut both = |m: &Vec<Vec<u8>>| (side.round(m).unwrap(), other.round(m).unwrap()).0;
    let r1 = both(&all(&[]));
    let r2 = both(&all(&[&r1]));
    let mut m3 = all(&[&r1, &r2]);
    let r3 = side.round(&m3).unwrap();
    m3[1][128] ^= u8::from(split);
    let mut m4 = all(&[&r1, &r2, &r3]);
    m4[3] = process(&d, 4, &[&r1, &r2, &other.round(&m3).unwrap()]);
    side.round(&m4).err()
}

#[test]
fn a_copied_dealer_opens_on_a_side_branch_only_where_sessions_are_not_bound() {
    assert_eq!((side_branch(false, false), side_branch(false, true)), (None, None));
    // The gate of party 4 keeps the opening of dealer 1 closed, and nobody is named.
    assert_eq!((side_branch(true, false), side_branch(true, true)), (None, Some(Abort::Nobody)));
}

#[test]
fn bound_keys_sign_in_each_form_that_has_the_option() {
    let seeds = Seeds::Fixed("bound forms");
    let cells =
        [(Suite::Masked65, 2, 2), (Suite::Flags65, 3, 5), (Suite::Seeded65, 2, 3), (Suite::Masked87, 3, 3)];
    for (suite, t, n) in cells {
        let (data, mut parties) = common::keygen(&mut Meter::new(n), suite, true, t, n, seeds).unwrap();
        let last: Vec<usize> = (n - t..n).collect();
        common::sign(&mut Meter::new(n), &data, &mut parties, &last, 1, seeds).unwrap();
    }
    let (data, parties) = common::keygen(&mut Meter::new(3), Suite::Masked65, true, 2, 3, seeds).unwrap();
    common::sign_pair(&mut Meter::new(3), &data, &parties, [0, 2], 1, seeds).unwrap();
}

#[test]
fn a_bound_party_refuses_a_request_without_the_list_and_signs_with_it() {
    let (g, parties) = keys(true);
    let p = [parties[0].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap()];
    let (_, requests, o1, _) = first_round(&g, p, 0);
    assert_eq!(p[0].commit(o1, &requests[0][..96], &[2; 48]).err(), Some(Abort::Refused));
    let mut signed = false;
    for n in 1..17 {
        let (mut s, requests, _, o2) = first_round(&g, p, n);
        let (o1, _) = p[0].offer(&[1; 48]);
        let (c1, _, v1) = p[0].commit(o1, &requests[0], &Seeds::Fixed("bs").get("next", 1, n)).unwrap();
        let (c2, _, v2) = p[1].commit(o2, &requests[1], &Seeds::Fixed("bs").get("next", 2, n)).unwrap();
        s.committed(&g, &[v1, v2]).unwrap();
        let reveals = s.reveal(b"", b"bound").unwrap();
        let (r1, x1) = p[0]
            .reveal(p[0].read_reveal(c1, &reveals[0]).unwrap(), p[0].group().gid(), 0b011, b"", b"bound")
            .unwrap();
        let (r2, x2) = p[1]
            .reveal(p[1].read_reveal(c2, &reveals[1]).unwrap(), p[1].group().gid(), 0b011, b"", b"bound")
            .unwrap();
        let signs = s.revealed(&g, &[x1, x2]).unwrap();
        let values = [p[0].sign(r1, &signs[0]).unwrap(), p[1].sign(r2, &signs[1]).unwrap()];
        if let Some(sig) = s.signed(&g, &values).unwrap() {
            stock::assert_verifies(g.public_key(), b"", b"bound", &sig);
            signed = true;
            break;
        }
    }
    assert!(signed);
}

#[test]
fn a_reveal_value_of_another_length_is_refused() {
    let (g, parties) = keys(true);
    let p = [parties[0].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap()];
    // The verdicts of the coordinator and of party 2 as the peer, when party 1's value has this length.
    let verdicts = |len: usize| {
        let (mut s, requests, o1, o2) = first_round(&g, p, 0);
        let again = first_round(&g, p, 0).3;
        let (c1, _, v1) = p[0].commit(o1, &requests[0], &[2; 48]).unwrap();
        let (c2, _, v2) = p[1].commit(o2, &requests[1], &[3; 48]).unwrap();
        let peer = p[1].commit(again, &requests[1], &[3; 48]).unwrap().0;
        s.committed(&g, &[v1, v2]).unwrap();
        let reveals = s.reveal(b"", b"length").unwrap();
        let mut x1 = p[0]
            .reveal(p[0].read_reveal(c1, &reveals[0]).unwrap(), p[0].group().gid(), 0b011, b"", b"length")
            .unwrap()
            .1;
        let x2 = p[1]
            .reveal(p[1].read_reveal(c2, &reveals[1]).unwrap(), p[1].group().gid(), 0b011, b"", b"length")
            .unwrap()
            .1;
        x1.resize(len, 0);
        let early = p[1].reveal_and_sign(
            p[1].read_reveal(peer, &reveals[1]).unwrap(),
            p[1].group().gid(),
            0b011,
            b"",
            b"length",
            &x1,
        );
        (s.revealed(&g, &[x1, x2]).err(), early.err())
    };
    assert_eq!(verdicts(128), (None, None));
    assert_eq!(verdicts(0), (Some(Abort::Nobody), Some(Abort::Malformed)));
    for len in [1, 80, 127, 129] {
        assert_eq!(verdicts(len), (Some(Abort::Party(1)), Some(Abort::Malformed)));
    }
}
