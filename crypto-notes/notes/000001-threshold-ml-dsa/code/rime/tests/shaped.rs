//! Shaped nonces: each suite signs, and each refusal has a twin that passes.
#[allow(dead_code)]
mod common;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use rime::shaped::ShapedSigner;
use rime::{Abort, Options, Relay, Session, Suite};

const BOUND: Options = Options { bound: true, wanted: false, attempts: 0 };

#[test]
fn each_suite_of_shaped_nonces_signs() {
    for (suite, t, n) in [
        (Suite::Shaped65, 2, 3),
        (Suite::ShapedFlags65, 3, 5),
        (Suite::Shaped87, 2, 2),
        (Suite::ShapedFlags87, 3, 4),
    ] {
        common::run_made(&mut Meter::new(n), suite, true, t, n, 2, Seeds::Fixed("shaped")).unwrap();
    }
}

#[test]
fn shaped_suites_take_bound_sessions_fewer_attempts_and_wanted_ones() {
    let keys: Vec<_> = (1..4).map(|i| rime::identity_key(&[i; 32]).unwrap()).collect();
    let taken = |bound, wanted, attempts| {
        Relay::new(&rime::describe_with(Suite::Shaped65, Options { bound, wanted, attempts }, 3, b"", &keys))
            .is_ok()
    };
    assert_eq!(
        [taken(true, false, 0), taken(false, false, 0), taken(true, true, 0), taken(true, false, 9)],
        [true, false, true, true]
    );
}

/// A key of 2 of 3 under a suite, and its parties.
fn key(suite: Suite, bound: bool) -> (Vec<u8>, Vec<common::Party>) {
    let options = Options { bound, ..BOUND };
    common::keygen_with(&mut Meter::new(3), suite, options, 2, 3, Seeds::Fixed("shaped keys")).unwrap()
}

#[test]
fn the_plain_calls_refuse_a_shaped_key_and_the_shaped_ones_a_plain_key() {
    for (suite, shaped) in [(Suite::Shaped65, true), (Suite::Masked65, false)] {
        let (data, parties) = key(suite, true);
        let plain = |p: &common::Party| rime::Signer::recover(&p.seed, &p.description, &data).unwrap();
        let (p, x) = (&parties[0], plain(&parties[0]));
        let g = rime::group(&p.description, &data).unwrap();
        assert_eq!(ShapedSigner::recover(&p.seed, &p.description, &data).is_ok(), shaped);
        let (offer, hd) = x.offer(&[1; 48]);
        let h2 = plain(&parties[1]).offer(&[2; 48]).1;
        let request = Session::begin(&g, 3, &[hd, h2], &[[1; 32], [2; 32]]).unwrap().1.remove(0);
        assert_eq!(x.commit(offer, &request, &[3; 48]).is_ok(), !shaped);
    }
}

/// A shaped session of parties 1 and 2 up to Reveal, where party 1 may take a state of another key or approve another
/// message.
fn session(other: bool, msg: &[u8]) -> Result<(), Abort> {
    let (data, parties) = key(Suite::Shaped65, true);
    let recover =
        |p: &common::Party, data: &[u8]| ShapedSigner::recover(&p.seed, &p.description, data).unwrap();
    let (x, y) = (recover(&parties[0], &data), recover(&parties[1], &data));
    let g = rime::group(&parties[0].description, &data).unwrap();
    let stranger = {
        let (data, parties) =
            common::keygen_with(&mut Meter::new(3), Suite::Shaped65, BOUND, 2, 3, Seeds::Fixed("other"))
                .unwrap();
        recover(&parties[0], &data)
    };
    let (offer, hd) = if other { stranger.offer(&[1; 48]) } else { x.offer(&[1; 48]) };
    let (o2, h2) = y.offer(&[2; 48]);
    let (mut s, q) = Session::begin(&g, 3, &[hd, h2], &[[1; 32], [2; 32]])?;
    let (a, b) = (x.commit(offer, &q[0], &[3; 48])?, y.commit(o2, &q[1], &[4; 48])?);
    s.committed(&g, &[a.2, b.2])?;
    let q = s.reveal(b"", b"m")?;
    x.reveal(x.read_reveal(a.0, &q[0])?, g.gid(), 3, b"", msg).map(|_| ())
}

#[test]
fn a_shaped_step_refuses_a_state_of_another_key_and_an_unapproved_message() {
    assert_eq!(
        [session(false, b"m"), session(true, b"m"), session(false, b"n")],
        [Ok(()), Err(Abort::Refused), Err(Abort::Refused)]
    );
}

/// One signature in one round trip, where a byte of the request to the remote party may be altered, counted from its
/// end, or the remote party may approve another message.
fn paired(suite: Suite, pair: [usize; 2], back: Option<usize>, msg: &[u8]) -> Result<(), String> {
    let ((data, parties), mut meter) = (key(suite, true), Meter::new(3));
    meter.tamper(move |hop, mut m| {
        if let (Phase::Online, 0, false, Some(back)) = (hop.phase, hop.step, hop.from_party, back) {
            *m.iter_mut().nth_back(back).unwrap() ^= 1;
        }
        Some(m)
    });
    common::shaped::sign_pair(&mut meter, &data, &parties, pair, msg, Seeds::Fixed("paired")).map(drop)
}

#[test]
fn two_signers_sign_with_shaped_nonces_in_one_round_trip() {
    for suite in [Suite::Shaped65, Suite::ShapedFlags65] {
        for pair in [[0, 2], [2, 0]] {
            assert_eq!(paired(suite, pair, None, b"m"), Ok(()));
            assert_eq!(paired(suite, pair, None, b"n").unwrap_err(), "Refused");
            // The request ends with the local signer's gated seed, its tag and its gate.
            for back in [127, 79, 47, 0] {
                assert_eq!(paired(suite, pair, Some(back), b"m").unwrap_err(), "Nobody");
            }
        }
    }
}

/// Sessions of 3 of 3 with shaped nonces and wanted attempts until one signs: party 2 beside the coordinator answers
/// first, the others answer the attempts that it accepted. A twin where party 3 answers an unwanted attempt names it.
fn wanted(spoil: bool) -> Result<bool, Abort> {
    let options = Options { bound: true, wanted: true, attempts: 0 };
    let (data, parties) =
        common::keygen_with(&mut Meter::new(3), Suite::Shaped65, options, 3, 3, Seeds::Fixed("wanted"))
            .unwrap();
    let g = rime::group(&parties[0].description, &data)?;
    let xs: Vec<&ShapedSigner> = parties.iter().map(|p| p.shaped.as_ref().unwrap()).collect();
    for s in 0..64u8 {
        let (offers, handles): (Vec<_>, Vec<_>) =
            xs.iter().map(|x| x.offer(&[s + x.party() as u8; 48])).unzip();
        let (mut session, q) = Session::begin(&g, 7, &handles, &[[s; 32]; 3])?;
        let each = xs.iter().zip(offers).zip(&q).map(|((x, o), b)| x.commit(o, b, &[s + 9; 48]));
        let (states, values): (Vec<_>, Vec<_>) =
            each.collect::<Result<Vec<_>, _>>()?.into_iter().map(|x| (x.0, x.2)).unzip();
        session.committed(&g, &values)?;
        let q = session.reveal(b"", b"wanted")?;
        let each = xs
            .iter()
            .zip(states)
            .zip(&q)
            .map(|((x, c), b)| x.reveal(x.read_reveal(c, b)?, g.gid(), 7, b"", b"wanted"));
        let (mut revealed, values): (Vec<_>, Vec<_>) =
            each.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
        let request = match session.revealed_first(&g, &values, 2) {
            Err(Abort::Nobody) => continue,
            other => other?,
        };
        let (second, picks) = match xs[1].sign_wanted(revealed.remove(1), &request) {
            Err(Abort::Refused) => continue,
            other => other?,
        };
        let Some(mut requests) = session.follow(&g, &second, picks)? else { continue };
        if spoil {
            let at = requests[1].len() - 4;
            requests[1][at..].copy_from_slice(&[0xff; 4]);
            requests[1][at + 3] &= (1 << (g.row().attempts() % 8).max(1)) - 1;
        }
        let third = xs[2].sign_wanted(revealed.remove(1), &requests[1])?.0;
        let first = xs[0].sign_wanted(revealed.remove(0), &requests[0])?.0;
        if let Some(sig) = session.signed(&g, &[first, second, third])? {
            harness::stock::assert_verifies(g.public_key(), b"", b"wanted", &sig);
            return Ok(true);
        }
    }
    Ok(false)
}

#[test]
fn wanted_attempts_sign_with_shaped_nonces_and_name_a_signer_that_answers_another() {
    assert_eq!(wanted(false), Ok(true));
    assert_eq!(wanted(true), Err(Abort::Party(3)));
}

#[test]
fn commit_refuses_an_offer_handle_or_list_that_does_not_fit() {
    let (data, parties) = key(Suite::Shaped65, true);
    let other =
        common::keygen_with(&mut Meter::new(3), Suite::Shaped65, BOUND, 2, 3, Seeds::Fixed("other")).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let (x, stranger) = (parties[0].shaped.as_ref().unwrap(), other.1[0].shaped.as_ref().unwrap());
    let request =
        Session::begin(&g, 3, &[x.offer(&[1; 48]).1, vec![2; 64]], &[[1; 32], [2; 32]]).unwrap().1.remove(0);
    // The request is the handle, the salt, the signer set and the handles of its members.
    let commit = |by: &ShapedSigner, at: usize, change: u8, len: usize| {
        let mut request = request[..len].to_vec();
        request[at] ^= change;
        x.commit(by.offer(&[1; 48]).0, &request, &[3; 48]).err()
    };
    let (refused, whole) = (Some(Abort::Refused), request.len());
    assert_eq!(commit(x, 0, 0, whole), None);
    assert_eq!(commit(stranger, 0, 0, whole), refused, "an offer of another key");
    assert_eq!(commit(x, 0, 1, whole), refused, "another handle");
    assert_eq!(commit(x, 96, 5, whole), refused, "a set without the party");
    assert_eq!(commit(x, 98, 1, whole), refused, "a list without its handle");
    assert_eq!(commit(x, 0, 0, 96), refused, "a session that is not bound");
    // A source that repeats the bytes of the offer is stopped, as in the other forms.
    let guarded =
        |next| rime::unless_stuck(&request, x.commit(x.offer(&[1; 48]).0, &request, &[next; 48])).err();
    assert_eq!([guarded(1), guarded(3)], [refused, None]);
}

/// What the three calls of Sign give party 1 of a key of 3 of 3, each on a state of its own. The request for
/// sign_wanted ends with a list that wants all attempts.
fn calls(suite: Suite, wanted: bool) -> [Option<Abort>; 4] {
    let options = Options { wanted, ..BOUND };
    let (data, parties) =
        common::keygen_with(&mut Meter::new(3), suite, options, 3, 3, Seeds::Fixed("calls")).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let xs: Vec<&ShapedSigner> = parties.iter().map(|p| p.shaped.as_ref().unwrap()).collect();
    let (len, last) = (g.row().attempts().div_ceil(8), g.row().attempts() % 8);
    let revealed = || {
        let (offers, handles): (Vec<_>, Vec<_>) = xs.iter().map(|x| x.offer(&[x.party() as u8; 48])).unzip();
        let (mut s, q) = Session::begin(&g, 7, &handles, &[[1; 32]; 3]).unwrap();
        let each = xs.iter().zip(offers).zip(&q).map(|((x, o), b)| x.commit(o, b, &[9; 48]).unwrap());
        let (states, values): (Vec<_>, Vec<_>) = each.map(|x| (x.0, x.2)).unzip();
        s.committed(&g, &values).unwrap();
        let q = s.reveal(b"", b"m").unwrap();
        let each = xs.iter().zip(states).zip(&q);
        let each =
            each.map(|((x, c), b)| x.reveal(x.read_reveal(c, b).unwrap(), g.gid(), 7, b"", b"m").unwrap());
        let (mut states, values): (Vec<_>, Vec<_>) = each.unzip();
        let mut plain = if wanted {
            s.revealed_first(&g, &values, 1).unwrap()
        } else {
            s.revealed(&g, &values).unwrap().remove(0)
        };
        plain.truncate(plain.len() - if wanted { len } else { 0 });
        (states.remove(0), plain)
    };
    let (a, b, c, d) = (revealed(), revealed(), revealed(), revealed());
    let list = [vec![0xff; len - 1], vec![(1 << last) - 1]].concat();
    [
        xs[0].sign(a.0, &a.1).err(),
        xs[0].flag(b.0, &b.1).err(),
        xs[0].sign_wanted(c.0, &[c.1, list].concat()).err(),
        xs[0].sign_wanted(d.0, &[0; 1]).err(),
    ]
}

#[test]
fn each_call_of_sign_serves_its_own_form_alone() {
    let (no, short) = (Some(Abort::Refused), Some(Abort::Malformed));
    assert_eq!(calls(Suite::Shaped65, false), [None, no, no, no]);
    assert_eq!(calls(Suite::ShapedFlags65, false), [no, None, no, no]);
    assert_eq!(calls(Suite::Shaped65, true), [no, no, None, short]);
}
