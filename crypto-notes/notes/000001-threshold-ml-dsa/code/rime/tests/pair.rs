//! Two signers in one round trip after the message, with the coordinator beside one of them.
#[allow(dead_code)]
mod common;

use harness::seed::Seeds;
use harness::stock;
use harness::{Meter, Phase, To};
use rime::{Abort, Session};

/// Signs one message with parties own and peer, where the peer's request may be altered. It gives the online rounds.
fn pair(alter: bool) -> Result<u64, String> {
    let seeds = Seeds::Fixed("pair");
    let mut meter = Meter::new(3);
    let (data, parties) = common::keygen(&mut meter, rime::Suite::Gaussian65, false, 2, 3, seeds).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let (own, peer) = (parties[0].signer.as_ref().unwrap(), parties[2].signer.as_ref().unwrap());
    let fmt = |e: Abort| format!("{e:?}");
    for session in 0..16u64 {
        let (o1, h1) = own.offer(&seeds.get("handle", 0, session));
        let (o2, h2) = peer.offer(&seeds.get("handle", 2, session));
        let salts: Vec<[u8; 32]> = vec![seeds.get("salt", 0, session), seeds.get("salt", 2, session)];
        let (mut s, requests) = Session::begin(&g, 0b101, &[h1, h2], &salts).map_err(fmt)?;
        let (c1, _, v1) = own.commit(o1, &requests[0], &seeds.get("next", 0, session)).map_err(fmt)?;
        let (c2, _, v2) = peer.commit(o2, &requests[1], &seeds.get("next", 2, session)).map_err(fmt)?;
        s.committed(&g, &[v1, v2]).map_err(fmt)?;
        meter.begin(Phase::Online);
        let reveals = s.reveal(b"", b"one trip").map_err(fmt)?;
        let (r1, sd1) = own
            .reveal(
                own.read_reveal(c1, &reveals[0]).map_err(fmt)?,
                own.group().gid(),
                0b101,
                b"",
                b"one trip",
            )
            .map_err(fmt)?;
        let mut request = s.pair_request(&g, 1, &reveals[1], &sd1).map_err(fmt)?;
        if alter {
            let last = request.len() - 1;
            request[last] ^= 1;
        }
        let replies = meter.round_by_value(&[2], vec![c2], To::All(&request), |_, c, b| {
            let (q, other) = peer.read_pair(c, b)?;
            Ok::<_, Abort>((
                (),
                peer.reveal_and_sign(q, peer.group().gid(), 0b101, b"", b"one trip", &other)?,
            ))
        });
        let reply = match replies.into_iter().next().unwrap() {
            Ok(((), reply)) => reply,
            Err(harness::Silence::Aborted(e)) => return Err(fmt(e)),
            Err(_) => return Err("Dropped".into()),
        };
        assert_eq!(s.split_reply(3, &reply[..47]), Err(Abort::Party(3)));
        let (sd2, peer_value) = s.split_reply(3, &reply).map_err(fmt)?;
        let signs = s.revealed(&g, &[sd1, sd2]).map_err(fmt)?;
        let own_value = own.sign(r1, &signs[0]).map_err(fmt)?;
        if let Some(sig) = s.signed(&g, &[own_value, peer_value]).map_err(fmt)? {
            stock::assert_verifies(g.public_key(), b"", b"one trip", &sig);
            return Ok(meter.of(Phase::Online).rounds);
        }
    }
    Err("no signature in 16 sessions".into())
}

#[test]
fn two_signers_sign_in_one_round_trip() {
    let rounds = pair(false).unwrap();
    assert_eq!(rounds, 1);
}

#[test]
fn the_peer_lays_a_wrong_seed_of_own_on_the_coordinator() {
    assert_eq!(pair(true).unwrap_err(), "Coordinator");
}

/// The online rounds of two signatures with accept bits first, where a byte of the peer's first request may be altered,
/// counted from its end.
fn flags(bound: bool, altered: Option<usize>) -> Result<(u64, u64), String> {
    let (mut meter, seeds) = (Meter::new(3), Seeds::Fixed("pair with flags 1"));
    let (data, parties) = common::keygen(&mut meter, rime::Suite::Flags65, bound, 2, 3, seeds).unwrap();
    meter.tamper(move |hop, mut message| {
        if let (Phase::Online, 0, false, Some(back)) = (hop.phase, hop.step, hop.from_party, altered) {
            let at = message.len() - back;
            message[at] ^= 1;
        }
        Some(message)
    });
    common::sign_pair(&mut meter, &data, &parties, [0, 2], 2, seeds)?;
    Ok((meter.of(Phase::Online).begun, meter.of(Phase::Online).rounds))
}

#[test]
fn with_accept_bits_first_two_signers_take_at_most_two_round_trips_a_session() {
    for bound in [false, true] {
        let (sessions, rounds) = flags(bound, None).unwrap();
        assert_eq!((sessions, rounds), (2, 4), "no session repeats");
        // Own's seed of the pad ends the request, or in a bound session stands before a tag and a gate. There the
        // coordinator can test none of the three, and a false gate leaves the peer's own seed closed.
        for back in if bound { vec![81, 49, 1] } else { vec![1] } {
            assert_eq!(flags(bound, Some(back)).unwrap_err(), if bound { "Nobody" } else { "Coordinator" });
        }
    }
}

#[test]
fn the_order_serves_two_signers_of_the_masked_and_flags_forms_alone() {
    use rime::Suite::{Flags65, Stamped87};
    for (suite, t, served) in [(Flags65, 2, true), (Flags65, 3, false), (Stamped87, 2, false)] {
        let (data, parties) =
            common::keygen(&mut Meter::new(3), suite, false, t, 3, Seeds::Fixed("who")).unwrap();
        let g = rime::group(&parties[0].description, &data).unwrap();
        let p: Vec<_> = parties[..t].iter().map(|p| p.signer.as_ref().unwrap()).collect();
        let (offers, handles): (Vec<_>, Vec<_>) = p.iter().map(|x| x.offer(&[1; 48])).unzip();
        let (mut s, requests) = Session::begin(&g, (1 << t) - 1, &handles, &vec![[0; 32]; t]).unwrap();
        // Before Reveal the call is out of order, whatever the form.
        assert_eq!(s.pair_request(&g, 1, &[], &[0; 48]).err(), Some(Abort::Refused));
        if suite == Flags65 {
            let each =
                p.iter().zip(offers).zip(&requests).map(|((x, o), b)| x.commit(o, b, &[2; 48]).unwrap());
            let (mut states, values): (Vec<_>, Vec<_>) = each.map(|(c, _, value)| (c, value)).unzip();
            s.committed(&g, &values).unwrap();
            let request = [&s.reveal(b"", b"m").unwrap()[0][..], &[0; 48]].concat();
            assert_eq!(
                p[0].read_pair(states.remove(0), &request).err(),
                (!served).then_some(Abort::Malformed)
            );
        } else {
            s.committed(&g, &vec![vec![0; 128 + 2560 * 9]; t]).unwrap();
            s.reveal(b"", b"m").unwrap();
        }
        // After Reveal a served row tests the value, here a false one, and the other rows refuse the call.
        let expected = if served { Abort::Party(1) } else { Abort::Refused };
        assert_eq!(s.pair_request(&g, 1, &[], &[0; 48]).err(), Some(expected));
    }
}
