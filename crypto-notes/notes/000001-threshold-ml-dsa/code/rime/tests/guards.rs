//! Checks that all forms share: a state serves its own party alone, lengths are exact, and a coordinator takes its
//! steps in order. Each refusal has a twin that passes.
#[allow(dead_code)]
mod common;

use harness::seed::Seeds;
use harness::{Hop, Meter, Phase};
use rime::{Abort, Batch, Form, Group, OpenCommitted, OpenCoordinator, OpenSigner, Session, Suite};
use std::cell::RefCell;
use std::rc::Rc;

const SEEDS: Seeds = Seeds::Fixed("guards");
const SALTS: [[u8; 32]; 2] = [[1; 32], [2; 32]];

fn key(suite: Suite, bound: bool) -> (Group, Vec<common::Party>) {
    let (data, parties) = common::keygen(&mut Meter::new(3), suite, bound, 2, 3, SEEDS).unwrap();
    (rime::group(&parties[0].description, &data).unwrap(), parties)
}

/// The signer set, the context and the message of each session here.
const ASKED: (u16, &[u8], &[u8]) = (3, b"", b"m");
/// Each form, with the number of its last step.
const FORMS: [(Suite, usize); 5] = [
    (Suite::Masked65, 4),
    (Suite::Flags65, 5),
    (Suite::Open65, 4),
    (Suite::Stamped87, 4),
    (Suite::Plain87, 3),
];

type Revealing = (OpenCoordinator, [OpenCommitted; 2], Vec<Vec<u8>>);

/// Parties 1 and 2 of the open form up to their Reveal requests, where by(k) runs step number k for party 1.
fn open_steps<'a>(
    g: &Group,
    two: &OpenSigner,
    by: impl Fn(usize) -> &'a OpenSigner,
) -> Result<Revealing, Abort> {
    let mut s = OpenCoordinator::new(g, &[1, 2, 3])?;
    let q = s.offer(g, &SALTS)?;
    let ((o1, h1), (o2, h2)) = (by(0).offer(&q[0], &[1; 48])?, two.offer(&q[1], &[2; 48])?);
    let q = s.begin(g, &[h1, h2], &SALTS)?;
    let (a, b) = (by(1).commit(o1, &q[0], &[3; 48])?, two.commit(o2, &q[1], &[4; 48])?);
    s.committed(g, &[a.2, b.2])?;
    let q = s.reveal(g, b"", b"m", &[5; 32])?;
    Ok((s, [a.0, b.0], q))
}

/// A session of parties 1 and 2, in which the party at place at(k) runs step number k on the state and the request of
/// party 1, whose application approves x.
fn steps(suite: Suite, at: impl Fn(usize) -> usize, x: (u16, &[u8], &[u8])) -> Result<(), Abort> {
    let form = suite.form();
    if form == Form::Open {
        let (g, all) = common::open_key(2, 3, SEEDS);
        let (by, two) = (|k| &all[at(k)], &all[1]);
        let (mut s, [a, b], q) = open_steps(&g, two, by)?;
        let a = by(3).reveal(by(2).read_reveal(a, &q[0])?, g.gid(), x.0, x.1, x.2)?;
        let b = two.reveal(two.read_reveal(b, &q[1])?, g.gid(), 3, b"", b"m")?;
        return by(4).sign(a.0, &s.revealed(&g, &[a.1, b.1])?[0]).map(|_| ());
    }
    let (g, parties) = &key(suite, false);
    let (by, two) = (|k| parties[at(k)].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap());
    let ((o1, h1), (o2, h2)) = (by(0).offer(&[1; 48]), two.offer(&[2; 48]));
    if form == Form::Stamped || form == Form::Plain {
        let (batch, q) = Batch::begin(g, 3, &[h1, h2], &SALTS)?;
        let (a, b) = (by(1).commit_once(o1, &q[0], &[3; 48])?, two.commit_once(o2, &q[1], &[4; 48])?);
        let listed = batch.committed(g, &[a.2, b.2])?.0;
        if form == Form::Plain {
            let q = listed.sign_plain(g, &[5; 32], b"", b"m")?.1;
            return by(3)
                .sign_once(by(2).ask_plain(a.0, &q[0])?, by(3).group().gid(), x.0, x.1, x.2)
                .map(|_| ());
        }
        let q = listed.bind();
        let (a, b) = (by(2).bind(a.0, &q[0])?, two.bind(b.0, &q[1])?);
        let q = listed.bound(g, &[a.1, b.1])?.sign(g, b"", b"m").map_err(|e| e.abort)?.1;
        return by(4).sign_once(by(3).ask(a.0, &q[0])?, by(4).group().gid(), x.0, x.1, x.2).map(|_| ());
    }
    let (mut s, q) = Session::begin(g, 3, &[h1, h2], &SALTS)?;
    let (a, b) = (by(1).commit(o1, &q[0], &[3; 48])?, two.commit(o2, &q[1], &[4; 48])?);
    s.committed(g, &[a.2, b.2])?;
    let q = s.reveal(b"", b"m")?;
    let a = by(3).reveal(by(2).read_reveal(a.0, &q[0])?, by(3).group().gid(), x.0, x.1, x.2)?;
    let b = two.reveal(two.read_reveal(b.0, &q[1])?, two.group().gid(), 3, b"", b"m")?;
    let q = s.revealed(g, &[a.1, b.1])?;
    if form == Form::Masked {
        return by(4).sign(a.0, &q[0]).map(|_| ());
    }
    let flagged = by(4).flag(a.0, &q[0])?.0;
    by(5).respond_to(flagged, &[&q[0][..64], &[1]].concat()).map(|_| ())
}

#[test]
fn each_step_refuses_the_state_of_another_party() {
    for (suite, last) in FORMS {
        for at in 1..=last + 1 {
            let end = steps(suite, |k| usize::from(k == at), ASKED);
            assert_eq!(end, if at > last { Ok(()) } else { Err(Abort::Refused) }, "{suite:?}, step {at}");
        }
    }
}

#[test]
fn each_form_signs_what_the_application_approved_and_nothing_else() {
    for (suite, _) in FORMS {
        assert_eq!(steps(suite, |_| 0, ASKED), Ok(()));
        for other in [(5, &b""[..], &b"m"[..]), (3, b"c", b"m"), (3, b"", b"n"), (3, b"m", b"")] {
            assert_eq!(steps(suite, |_| 0, other), Err(Abort::Refused), "{suite:?}");
        }
    }
}

/// The reply of party 2 as the peer of party 1, on a request after an edit, where its application approves msg and
/// drops the first cut bytes of the value of party 1 (outside the open form, where the call keeps this value).
fn peer(suite: Suite, edit: impl Fn(&mut Vec<u8>), msg: &[u8], cut: usize) -> Result<(), Abort> {
    if suite == Suite::Open65 {
        let (g, x) = common::open_key(2, 3, SEEDS);
        let (mut s, [a, b], q) = open_steps(&g, &x[1], |_| &x[0])?;
        let early = x[0].reveal(x[0].read_reveal(a, &q[0])?, g.gid(), 3, b"", b"m")?.1;
        let mut request = s.request_pair(&g, 1, &early)?;
        edit(&mut request);
        return x[1].reveal_and_sign(x[1].read_pair(b, &request)?, g.gid(), 3, b"", msg).map(|_| ());
    }
    let (g, parties) = key(suite, false);
    let (one, two) = (parties[0].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap());
    let ((o1, h1), (o2, h2)) = (one.offer(&[1; 48]), two.offer(&[2; 48]));
    let (mut s, q) = Session::begin(&g, 3, &[h1, h2], &SALTS)?;
    let (a, b) = (one.commit(o1, &q[0], &[3; 48])?, two.commit(o2, &q[1], &[4; 48])?);
    s.committed(&g, &[a.2, b.2])?;
    let q = s.reveal(b"", b"m")?;
    let early = one.reveal(one.read_reveal(a.0, &q[0])?, one.group().gid(), 3, b"", b"m")?.1;
    let mut request = s.pair_request(&g, 1, &q[1], &early)?;
    edit(&mut request);
    let (q, other) = two.read_pair(b.0, &request)?;
    match suite.form() {
        Form::Masked => two.reveal_and_sign(q, two.group().gid(), 3, b"", msg, &other[cut..]).map(|_| ()),
        _ => two.reveal_and_flag(q, two.group().gid(), 3, b"", msg, &other[cut..]).map(|_| ()),
    }
}

#[test]
fn the_peer_of_two_signers_needs_an_approval_and_a_whole_request() {
    for suite in [Suite::Masked65, Suite::Flags65, Suite::Open65] {
        assert_eq!(peer(suite, |_| (), b"m", 0), Ok(()));
        assert_eq!(peer(suite, |_| (), b"m", 1).err(), (suite != Suite::Open65).then_some(Abort::Malformed));
        assert_eq!(peer(suite, |_| (), b"n", 0), Err(Abort::Refused));
        assert_eq!(peer(suite, |r| r.truncate(47), b"m", 0), Err(Abort::Malformed));
    }
}

#[test]
fn the_order_for_two_signers_serves_two_signers_alone() {
    let (data, parties) = common::keygen(&mut Meter::new(3), Suite::Masked65, false, 3, 3, SEEDS).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let signer = |i: usize| parties[i].signer.as_ref().unwrap();
    let (offers, handles): (Vec<_>, Vec<_>) = (0..3).map(|i| signer(i).offer(&[i as u8; 48])).unzip();
    let (mut s, q) = Session::begin(&g, 7, &handles, &[[1; 32]; 3]).unwrap();
    let made = offers.into_iter().enumerate().map(|(i, o)| signer(i).commit(o, &q[i], &[9; 48]).unwrap());
    let (mut states, values): (Vec<_>, Vec<_>) = made.map(|x| (x.0, x.2)).unzip();
    s.committed(&g, &values).unwrap();
    let q = s.reveal(b"", b"m").unwrap();
    assert_eq!(s.pair_request(&g, 1, &q[2], &[0; 48]).err(), Some(Abort::Refused));
    let request = [&q[2][..], &[0; 48]].concat();
    assert_eq!(signer(2).read_pair(states.remove(2), &request).err(), Some(Abort::Malformed));
    assert!(signer(1).read_reveal(states.remove(1), &q[1]).is_ok());
}

#[test]
fn the_same_holds_in_the_open_form() {
    let (g, x) = common::open_key(3, 3, SEEDS);
    let mut s = OpenCoordinator::new(&g, &[1, 2, 3]).unwrap();
    let q = s.offer(&g, &[[7; 32]; 3]).unwrap();
    let (offers, handles): (Vec<_>, Vec<_>) =
        (0..3).map(|i| x[i].offer(&q[i], &[i as u8; 48]).unwrap()).unzip();
    let q = s.begin(&g, &handles, &[[1; 32]; 3]).unwrap();
    let made = offers.into_iter().enumerate().map(|(i, o)| x[i].commit(o, &q[i], &[9; 48]).unwrap());
    let (mut states, values): (Vec<_>, Vec<_>) = made.map(|x| (x.0, x.2)).unzip();
    s.committed(&g, &values).unwrap();
    let q = s.reveal(&g, b"", b"m", &[5; 32]).unwrap();
    let early = common::frame(g.gid(), 1, 3, &q[0], &[0; 4867]);
    assert_eq!(s.request_pair(&g, 1, &early).err(), Some(Abort::Refused));
    let request = [&q[2][..], &[0; 48 + 4627]].concat();
    assert_eq!(x[2].read_pair(states.remove(2), &request).err(), Some(Abort::Malformed));
    assert!(x[1].read_reveal(states.remove(1), &q[1]).is_ok());
}

#[test]
fn a_key_takes_the_steps_of_its_own_form_alone() {
    for suite in [Suite::Masked65, Suite::Open65, Suite::Stamped87] {
        let (data, parties) = common::keygen(&mut Meter::new(3), suite, false, 2, 3, SEEDS).unwrap();
        let (p, g) = (&parties[0], rime::group(&parties[0].description, &data).unwrap());
        let (one, form) = (rime::Signer::recover(&p.seed, &p.description, &data).unwrap(), suite.form());
        let request = |tail: &[u8]| [&one.offer(&[1; 48]).1, &[0; 32][..], tail].concat();
        let masked = one.commit(one.offer(&[1; 48]).0, &request(&[]), &[2; 48]);
        let once = one.commit_once(one.offer(&[1; 48]).0, &request(&[3, 0]), &[2; 48]);
        let handles = [vec![1; 64], vec![2; 64]];
        assert_eq!(masked.is_ok(), form == Form::Masked);
        assert_eq!(once.is_ok(), form == Form::Stamped);
        assert_eq!(OpenSigner::recover(&p.seed, &p.description, &data).is_ok(), form == Form::Open);
        assert_eq!(OpenCoordinator::new(&g, &[1, 2, 3]).is_ok(), form == Form::Open);
        assert_eq!(Batch::begin(&g, 3, &handles, &SALTS).is_ok(), form == Form::Stamped);
    }
}

/// The messages to and from party 2 that a run bears with one byte more, or with one byte less. A refused message from
/// party 2 names it, outside key generation and unless it is empty.
fn borne(suite: Suite, bound: bool, more: bool) -> Vec<(Phase, usize, bool)> {
    let run = |k: usize| {
        let (mut meter, seen, mut count) = (Meter::new(3), Rc::new(RefCell::new(None)), 0);
        let place = seen.clone();
        meter.tamper(move |hop: Hop, mut message| {
            count += usize::from(hop.party == 1);
            if hop.party == 1 && count == k {
                if more {
                    message.push(0)
                } else {
                    message.truncate(message.len().max(1) - 1)
                }
                *place.borrow_mut() = Some(((hop.phase, hop.step, hop.from_party), message.is_empty()));
            }
            Some(message)
        });
        let end =
            common::keygen(&mut meter, suite, bound, 2, 3, SEEDS).and_then(|(data, mut parties)| match suite
                .form()
            {
                Form::Stamped | Form::Plain => {
                    common::sign_once(&mut meter, &data, &parties, &[0, 1], b"", 1, SEEDS).map(|_| ())
                }
                _ => common::sign(&mut meter, &data, &mut parties, &[0, 1], 1, SEEDS).map(|_| ()),
            });
        (seen.take(), end)
    };
    let each = (1..).map(run).map_while(|(place, end)| place.map(|p| (p, end)));
    let named = |((p, empty), end): (((Phase, usize, bool), bool), Result<_, _>)| match end {
        Ok(()) => Some(p),
        Err(e) => {
            let name = if p.0 == Phase::Keygen || empty { "Nobody" } else { "Party(2)" };
            assert!(!p.2 || e == name, "{suite:?}: {p:?} ends in {e}");
            None
        }
    };
    each.filter_map(named).collect()
}

/// The requests that start a run and, outside the open form, those that ask for a first handle are empty, and nobody
/// reads them. The message ends the Reveal request, so that a change there gives a message that was not approved.
fn exact(more: bool) {
    let empty = [(Phase::Keygen, 0, false), (Phase::Offline, 0, false)];
    for (suite, bound) in [(Suite::Masked65, false), (Suite::Masked65, true), (Suite::Flags65, false)] {
        assert_eq!(borne(suite, bound, more), empty);
    }
    for suite in [Suite::Stamped87, Suite::Plain87] {
        assert_eq!(borne(suite, false, more), empty);
    }
    assert_eq!(borne(Suite::Open65, false, more), empty[..1]);
}

#[test]
fn no_message_takes_a_byte_more() {
    exact(true);
}

#[test]
fn no_message_takes_a_byte_less() {
    exact(false);
}

#[test]
fn the_coordinator_takes_its_steps_in_order_and_with_one_value_each() {
    let refused = Some(Abort::Refused);
    for suite in [Suite::Masked65, Suite::Flags65] {
        let (g, parties) = key(suite, false);
        let (one, two) = (parties[0].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap());
        let ((o1, h1), (o2, h2)) = (one.offer(&[1; 48]), two.offer(&[2; 48]));
        let handles = [h1, h2];
        for set in [1, 7, 1 + 8] {
            assert_eq!(Session::begin(&g, set, &handles, &SALTS).err(), refused);
        }
        assert_eq!(Session::begin(&g, 3, &handles[..1], &SALTS).err(), refused);
        assert_eq!(Session::begin(&g, 3, &handles, &SALTS[..1]).err(), refused);
        let (mut s, q) = Session::begin(&g, 3, &handles, &SALTS).unwrap();
        let (a, b) = (one.commit(o1, &q[0], &[3; 48]).unwrap(), two.commit(o2, &q[1], &[4; 48]).unwrap());
        let values = [a.2, b.2];
        assert_eq!(s.reveal(b"", b"m").err(), refused);
        assert_eq!(s.committed(&g, &values[..1]).err(), refused);
        s.committed(&g, &values).unwrap();
        assert_eq!(s.committed(&g, &values).err(), refused);
        assert_eq!(s.revealed(&g, &values).err(), refused);
        assert_eq!(s.reveal(&[0; 256], b"m").err(), refused);
        let q = s.reveal(&[0; 255], b"m").unwrap();
        let a =
            one.reveal(one.read_reveal(a.0, &q[0]).unwrap(), one.group().gid(), 3, &[0; 255], b"m").unwrap();
        let b =
            two.reveal(two.read_reveal(b.0, &q[1]).unwrap(), two.group().gid(), 3, &[0; 255], b"m").unwrap();
        let none = [vec![0; g.row().attempts().div_ceil(8)], vec![0; g.row().attempts().div_ceil(8)]];
        assert_eq!([s.signed(&g, &none).err(), s.flagged(&g, &none).err()], [refused; 2]);
        s.revealed(&g, &[a.1, b.1]).unwrap();
        assert_eq!(s.responded(&g, &none).err(), refused);
        // Each form refuses the call of the other, and takes its own once.
        let masked = suite == Suite::Masked65;
        let other = if masked { s.flagged(&g, &none).err() } else { s.signed(&g, &none).err() };
        assert_eq!(other, refused);
        for again in [false, true] {
            assert_eq!(s.signed(&g, &none).is_ok(), masked && !again);
            assert_eq!(s.flagged(&g, &none).is_ok(), !masked && !again);
        }
    }
}

#[test]
fn a_bound_commit_needs_a_quorum_that_holds_the_party() {
    let (g, parties) = key(Suite::Masked65, true);
    let one = parties[0].signer.as_ref().unwrap();
    for (set, fine) in [(3u16, true), (5, true), (6, false), (7, false), (9, false)] {
        let (offer, hd) = one.offer(&[1; 48]);
        let mut request = Session::begin(&g, 3, &[hd, vec![2; 64]], &SALTS).unwrap().1.remove(0);
        request[96..98].copy_from_slice(&set.to_le_bytes());
        assert_eq!(one.commit(offer, &request, &[3; 48]).is_ok(), fine);
    }
}

#[test]
fn the_judge_takes_one_value_of_each_signer() {
    let (g, x) = common::open_key(2, 3, SEEDS);
    let refused = Some(Abort::Refused);
    let mut s = OpenCoordinator::new(&g, &[1, 2, 3]).unwrap();
    assert_eq!(s.offer(&g, &SALTS[..1]).err(), refused);
    let q = s.offer(&g, &SALTS).unwrap();
    let ((o1, h1), (o2, h2)) = (x[0].offer(&q[0], &[1; 48]).unwrap(), x[1].offer(&q[1], &[2; 48]).unwrap());
    let handles = [h1, h2];
    assert_eq!(s.begin(&g, &handles[..1], &SALTS).err(), refused);
    assert_eq!(s.begin(&g, &handles, &SALTS[..1]).err(), refused);
    let q = s.begin(&g, &handles, &SALTS).unwrap();
    let values = [x[0].commit(o1, &q[0], &[3; 48]).unwrap().2, x[1].commit(o2, &q[1], &[4; 48]).unwrap().2];
    assert_eq!(s.committed(&g, &values[..1]).err(), refused);
    s.committed(&g, &values).unwrap();
    assert_eq!(s.reveal(&g, &[0; 256], b"m", &[5; 32]).err(), refused);
    assert_eq!(s.request_pair(&g, 1, &[]).err(), refused);
    let q = s.reveal(&g, &[0; 255], b"m", &[5; 32]).unwrap();
    let early = common::frame(g.gid(), 1, 3, &q[0], &[0; 4867]);
    assert_eq!(s.request_pair(&g, 1, &early).err(), Some(Abort::Party(1)));
}

#[test]
fn a_description_has_version_one_and_an_exact_length() {
    let d = key(Suite::Masked65, false).1.remove(0).description;
    let taken = |d: &[u8]| rime::Relay::new(d).map(|_| ());
    assert_eq!(taken(&d), Ok(()));
    for bad in [[&[2], &d[1..]].concat(), [&d[..], &[0]].concat(), d[..d.len() - 1].to_vec()] {
        assert_eq!(taken(&bad), Err(Abort::Malformed));
    }
    // The last of three identity keys takes the place of the second, and then of the first.
    for back in [1, 2] {
        let (at, mut twice) = (d.len() - 2592, d.clone());
        twice.copy_within(at.., at - back * 2592);
        assert_eq!(taken(&twice), Err(Abort::Malformed));
    }
}

#[test]
fn a_batch_takes_a_quorum_and_one_value_of_each_signer() {
    let (g, parties) = key(Suite::Plain87, false);
    let (one, two) = (parties[0].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap());
    let refused = Some(Abort::Refused);
    let signed = |commits: usize, signs: usize| {
        let ((o1, h1), (o2, h2)) = (one.offer(&[1; 48]), two.offer(&[2; 48]));
        let handles = [h1, h2];
        assert_eq!(Batch::begin(&g, 1 + 8, &handles, &SALTS).err(), refused);
        assert_eq!(Batch::begin(&g, 3, &handles, &SALTS[..1]).err(), refused);
        let (batch, q) = Batch::begin(&g, 3, &handles, &SALTS)?;
        let values = [one.commit_once(o1, &q[0], &[3; 48])?.2, two.commit_once(o2, &q[1], &[4; 48])?.2];
        let signing = batch.committed(&g, &values[..commits])?.0.sign_plain(&g, &[5; 32], b"", b"m")?.0;
        signing.signed(&g, &vec![vec![0; g.row().attempts().div_ceil(8)]; signs])
    };
    assert_eq!(signed(2, 2), Ok(None));
    assert_eq!([signed(1, 2).err(), signed(2, 1).err()], [refused; 2]);
}
