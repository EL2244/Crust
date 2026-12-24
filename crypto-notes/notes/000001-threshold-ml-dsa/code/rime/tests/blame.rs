//! A signer beside the coordinator cannot have an honest remote signer named. Each case has an honest twin.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::{Abort, Batch, Group, OpenCoordinator, Options, Revealed, Session, Signer, Suite};

const SEEDS: Seeds = Seeds::Fixed("blame");

/// A session of all three parties on a message, up to their Reveal values.
fn revealed(g: &Group, p: &[&Signer], msg: &[u8]) -> (Session, Vec<Revealed>, Vec<Vec<u8>>) {
    let (offers, handles): (Vec<_>, Vec<_>) = p.iter().map(|x| x.offer(&[x.party() as u8; 48])).unzip();
    let (mut s, requests) = Session::begin(g, 0b111, &handles, &[[7; 32]; 3]).unwrap();
    let each = p.iter().zip(offers).zip(&requests).map(|((x, o), b)| x.commit(o, b, &[9; 48]).unwrap());
    let (committed, values): (Vec<_>, Vec<_>) = each.map(|(c, _, value)| (c, value)).unzip();
    s.committed(g, &values).unwrap();
    let requests = s.reveal(b"", msg).unwrap();
    let each = p.iter().zip(committed).zip(&requests);
    let step = |((x, c), b): ((&&Signer, _), &Vec<u8>)| {
        x.reveal(x.read_reveal(c, b).unwrap(), x.group().gid(), 0b111, b"", msg)
    };
    let (states, values) = each.map(|x| step(x).unwrap()).unzip();
    (s, states, values)
}

#[test]
fn a_local_signer_is_named_for_bits_with_no_pick_and_for_picks_of_another_session() {
    let options = Options { bound: false, wanted: true, attempts: 0 };
    let (data, parties) =
        common::keygen_with(&mut Meter::new(3), Suite::Masked65, options, 3, 3, SEEDS).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let p: Vec<_> = parties.iter().map(|p| p.signer.as_ref().unwrap()).collect();
    // The session, and the value and picks of the local party 2, whose own list of wanted attempts may be cleared.
    let local = |msg: &[u8], cleared: bool| {
        let (mut s, mut states, values) = revealed(&g, &p, msg);
        let mut request = s.revealed_first(&g, &values, 2).unwrap();
        let at = request.len() - 4;
        if cleared {
            request[at..].fill(0);
        }
        let (value, picks) = p[1].sign_wanted(states.remove(1), &request).unwrap();
        (s, value, picks)
    };
    let (mut s, value, picks) = local(b"m", false);
    assert!(s.follow(&g, &value, picks).unwrap().is_some());
    let (mut s, _, empty) = local(b"m", true);
    assert_eq!(s.follow(&g, &value, empty).err(), Some(Abort::Party(2)));
    // The same handles, salts and commitments, on another message.
    let (mut s, _, _) = local(b"m", false);
    assert_eq!(s.follow(&g, &[0; 4], local(b"other", false).2).err(), Some(Abort::Party(2)));
    assert_eq!(s.follow(&g, &[0; 4], local(b"m", false).2), Ok(None));
}

#[test]
fn a_local_signer_is_named_for_picks_on_another_sum_or_list() {
    let options = Options { bound: false, wanted: true, attempts: 0 };
    let (data, parties) =
        common::keygen_with(&mut Meter::new(3), Suite::Masked65, options, 3, 3, SEEDS).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let p: Vec<_> = parties.iter().map(|p| p.signer.as_ref().unwrap()).collect();
    // The digest and the seed of party 1 in a session under another salt.
    let (offer, hd) = p[0].offer(&[5; 48]);
    let (state, _, value) = p[0].commit(offer, &[&hd[..], &[8; 32]].concat(), &[9; 48]).unwrap();
    let rest = vec![0; 128 + value.len() - 128 + 1];
    let request = [&hd[..], &[7, 0], &value[..64], &rest].concat();
    let seed =
        p[0].reveal(p[0].read_reveal(state, &request).unwrap(), p[0].group().gid(), 7, b"", b"").unwrap().1;
    // The local party 2 edits its own requests before it reads them.
    let follow = |sum: bool, list: bool| {
        let (mut s, _, values) = revealed(&g, &p, b"m");
        let mut third = s.revealed_first(&g, &values, 2).unwrap();
        let (offers, handles): (Vec<_>, Vec<_>) = p.iter().map(|x| x.offer(&[x.party() as u8; 48])).unzip();
        let (mut twin, first) = Session::begin(&g, 7, &handles, &[[7; 32]; 3]).unwrap();
        let each = p.iter().zip(offers).zip(&first).map(|((x, o), b)| x.commit(o, b, &[9; 48]).unwrap());
        let (mut states, values): (Vec<_>, Vec<_>) = each.map(|(c, _, value)| (c, value)).unzip();
        twin.committed(&g, &values).unwrap();
        let mut second = twin.reveal(b"", b"m").unwrap().remove(1);
        second[66 + 192] ^= u8::from(sum);
        if list {
            second[66..130].copy_from_slice(&value[..64]);
            third[64..112].copy_from_slice(&seed);
        }
        let state = p[1]
            .reveal(p[1].read_reveal(states.remove(1), &second).unwrap(), p[1].group().gid(), 7, b"", b"m")
            .unwrap()
            .0;
        s.follow(&g, &[0; 4], p[1].sign_wanted(state, &third).unwrap().1)
    };
    assert_eq!(follow(false, false), Ok(None));
    assert_eq!([follow(true, false).err(), follow(false, true).err()], [Some(Abort::Party(2)); 2]);
}

/// The peer's request, where the local party 2 hands over its Reveal value with the byte at place at changed.
fn early(suite: Suite, bound: bool, named: u16, at: Option<usize>) -> Result<Vec<u8>, Abort> {
    let (data, parties) = common::keygen(&mut Meter::new(3), suite, bound, 2, 3, SEEDS).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let change = |mut value: Vec<u8>| {
        match at {
            Some(at) if at < value.len() => value[at] ^= 1,
            Some(_) => value.push(0),
            None => (),
        }
        value
    };
    if suite == Suite::Open65 {
        let (mut s, x) = (OpenCoordinator::new(&g, &[1, 2, 3])?, common::open_key(2, 3, SEEDS).1);
        let q = s.offer(&g, &[[7; 32], [8; 32]])?;
        let ((o1, h1), (o2, h2)) = (x[0].offer(&q[0], &[1; 48])?, x[1].offer(&q[1], &[2; 48])?);
        let q = s.begin(&g, &[h1, h2], &[[1; 32], [2; 32]])?;
        let (a, b) = (x[0].commit(o1, &q[0], &[3; 48])?, x[1].commit(o2, &q[1], &[4; 48])?);
        s.committed(&g, &[a.2, b.2])?;
        let q = s.reveal(&g, b"", b"m", &[5; 32])?;
        let mut reply = x[1].reveal(x[1].read_reveal(b.0, &q[1])?, g.gid(), 3, b"", b"m")?.1;
        let value = change(reply.split_off(64));
        return s.request_pair(&g, named, &[reply, value].concat());
    }
    let (one, two) = (parties[0].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap());
    let ((o1, h1), (o2, h2)) = (one.offer(&[1; 48]), two.offer(&[2; 48]));
    let (mut s, q) = Session::begin(&g, 3, &[h1, h2], &[[1; 32], [2; 32]])?;
    let (a, b) = (one.commit(o1, &q[0], &[3; 48])?, two.commit(o2, &q[1], &[4; 48])?);
    s.committed(&g, &[a.2, b.2])?;
    let q = s.reveal(b"", b"m")?;
    let value = two.reveal(two.read_reveal(b.0, &q[1])?, two.group().gid(), 3, b"", b"m")?.1;
    s.pair_request(&g, named, &q[0], &change(value))
}

#[test]
fn a_false_value_of_the_local_signer_does_not_reach_the_peer() {
    for suite in [Suite::Masked65, Suite::Flags65, Suite::Open65] {
        assert!(early(suite, false, 2, None).is_ok());
        assert_eq!(early(suite, false, 2, Some(0)).err(), Some(Abort::Party(2)));
        assert_eq!(early(suite, false, 2, Some(usize::MAX)).err(), Some(Abort::Party(2)));
        assert_eq!(early(suite, false, 3, None).err(), Some(Abort::Refused));
    }
    // An audited seed and the signature on the session, in the open form.
    for at in [48, 300] {
        assert_eq!(early(Suite::Open65, false, 2, Some(at)).err(), Some(Abort::Party(2)));
    }
    // In a bound session the seed lies under a gate, and only the length can be tested.
    assert!(early(Suite::Masked65, true, 2, Some(0)).is_ok());
    assert_eq!(early(Suite::Masked65, true, 2, Some(usize::MAX)).err(), Some(Abort::Party(2)));
}

/// The ends of a call on values in which that of the second signer is empty, or one byte of ones.
fn ends<T>(values: &[Vec<u8>], mut call: impl FnMut(&[Vec<u8>]) -> Result<T, Abort>) -> [Option<Abort>; 2] {
    [vec![], vec![255]].map(|value| {
        let mut values = values.to_vec();
        values[1] = value;
        call(&values).err()
    })
}
const SILENT: [Option<Abort>; 2] = [Some(Abort::Nobody), Some(Abort::Party(2))];

#[test]
fn an_empty_value_names_nobody_in_a_session() {
    for (suite, bound) in [(Suite::Masked65, false), (Suite::Masked65, true), (Suite::Flags65, false)] {
        let (data, parties) = common::keygen(&mut Meter::new(2), suite, bound, 2, 2, SEEDS).unwrap();
        let g = rime::group(&parties[0].description, &data).unwrap();
        let p: Vec<_> = parties.iter().map(|p| p.signer.as_ref().unwrap()).collect();
        let (offers, v): (Vec<_>, Vec<_>) = p.iter().map(|x| x.offer(&[x.party() as u8; 48])).unzip();
        assert_eq!(ends(&v, |v| Session::begin(&g, 3, v, &[[7; 32]; 2])), SILENT);
        let (mut s, q) = Session::begin(&g, 3, &v, &[[7; 32]; 2]).unwrap();
        let each = p.iter().zip(offers).zip(&q).map(|((x, o), b)| x.commit(o, b, &[9; 48]).unwrap());
        let (states, v): (Vec<_>, Vec<_>) = each.map(|(c, _, value)| (c, value)).unzip();
        assert_eq!(ends(&v, |v| s.committed(&g, v)), SILENT);
        assert_eq!(
            s.committed(&g, &[vec![255], vec![]]).err(),
            Some(Abort::Nobody),
            "a false value beside silence"
        );
        s.committed(&g, &v).unwrap();
        let q = s.reveal(b"", b"m").unwrap();
        let read = |m: usize, c| p[m].reveal(p[m].read_reveal(c, &q[m]).unwrap(), g.gid(), 3, b"", b"m");
        let (states, v): (Vec<_>, Vec<_>) =
            states.into_iter().enumerate().map(|(m, c)| read(m, c).unwrap()).unzip();
        assert_eq!(ends(&v, |v| s.pair_request(&g, 2, &q[0], &v[1])), SILENT);
        assert_eq!(ends(&v, |v| s.split_reply(2, &v[1])), SILENT);
        assert_eq!(ends(&v, |v| s.revealed(&g, v)), SILENT);
        let (q, each) = (s.revealed(&g, &v).unwrap(), states.into_iter().enumerate());
        if suite == Suite::Masked65 {
            let v: Vec<_> = each.map(|(m, r)| p[m].sign(r, &q[m]).unwrap()).collect();
            assert_eq!(ends(&v, |v| s.signed(&g, v)), SILENT);
            continue;
        }
        let (states, v): (Vec<_>, Vec<_>) = each.map(|(m, r)| p[m].flag(r, &q[m]).unwrap()).unzip();
        assert_eq!(ends(&v, |v| s.flagged(&g, v)), SILENT);
        let q = s.flagged(&g, &v).unwrap().unwrap();
        let v: Vec<_> =
            states.into_iter().enumerate().map(|(m, f)| p[m].respond_to(f, &q[m]).unwrap()).collect();
        assert_eq!(ends(&v, |v| s.responded(&g, v)), SILENT);
    }
}

#[test]
fn an_empty_value_names_nobody_under_wanted_attempts() {
    let options = Options { bound: false, wanted: true, attempts: 0 };
    let (data, parties) =
        common::keygen_with(&mut Meter::new(3), Suite::Masked65, options, 3, 3, SEEDS).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let p: Vec<_> = parties.iter().map(|p| p.signer.as_ref().unwrap()).collect();
    let (mut s, _, v) = revealed(&g, &p, b"m");
    assert_eq!(ends(&v, |v| s.revealed_first(&g, v, 2)), SILENT);
    let follow = |v: &[Vec<u8>]| {
        let (mut s, mut states, values) = revealed(&g, &p, b"m");
        let request = s.revealed_first(&g, &values, 2)?;
        s.follow(&g, &v[1], p[1].sign_wanted(states.remove(1), &request)?.1)
    };
    assert_eq!(ends(&v, follow), SILENT);
}

#[test]
fn an_empty_value_names_nobody_in_a_batch() {
    let (data, parties) = common::keygen(&mut Meter::new(2), Suite::Stamped87, false, 2, 2, SEEDS).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let p: Vec<_> = parties.iter().map(|p| p.signer.as_ref().unwrap()).collect();
    // The batch up to a step, at which the value of the second signer is replaced.
    let run = |step: usize, value: &[u8]| {
        let with = |at: usize, mut v: Vec<Vec<u8>>| {
            if at == step {
                v[1] = value.to_vec();
            }
            v
        };
        let (offers, v): (Vec<_>, Vec<_>) = p.iter().map(|x| x.offer(&[x.party() as u8; 48])).unzip();
        let (batch, q) = Batch::begin(&g, 3, &with(0, v), &[[7; 32]; 2])?;
        let each = p.iter().zip(offers).zip(&q).map(|((x, o), b)| x.commit_once(o, b, &[9; 48]).unwrap());
        let (states, v): (Vec<_>, Vec<_>) = each.map(|(c, _, value)| (c, value)).unzip();
        let listed = batch.committed(&g, &with(1, v))?.0;
        let q = listed.bind();
        let (states, v): (Vec<_>, Vec<_>) =
            states.into_iter().enumerate().map(|(m, c)| p[m].bind(c, &q[m]).unwrap()).unzip();
        let (signing, q) = listed.bound(&g, &with(2, v))?.sign(&g, b"", b"m").map_err(|e| e.abort)?;
        let sign = |(m, c): (usize, _)| p[m].sign_once(p[m].ask(c, &q[m])?, g.gid(), 3, b"", b"m");
        let v = states.into_iter().enumerate().map(sign).collect::<Result<Vec<_>, _>>()?;
        signing.signed(&g, &with(3, v))
    };
    assert!(run(4, &[]).is_ok());
    for step in 0..4 {
        assert_eq!([run(step, &[]).err(), run(step, &[255]).err()], SILENT);
    }
}
