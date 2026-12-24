//! The judges of the open and clear forms on bare values: silence, modes, the local value and the order of disputes.
use crate::clear::ClearSigner;
use crate::clear_judge::{ClearSession, Judged};
use crate::dispute::Attested;
use crate::judge::OpenSession;
use crate::{Abort, ClearCommitted, ClearGroup, Key, KeyGen, Next, Parties, Relay, Signer, Suite};
use crate::{describe, group, identity_key};

fn run(d: &[u8], seeds: &[Key], fresh: u8) -> Option<Vec<u8>> {
    let mut relay = Relay::new(d).unwrap();
    let start = |(i, s)| KeyGen::start_at(i as u16 + 1, s, d, &[fresh; 32]).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = seeds.iter().enumerate().map(start).unzip();
    while !runs.is_empty() {
        let replies = relay.round(&sent).unwrap();
        sent.clear();
        for (run, reply) in core::mem::take(&mut runs).into_iter().zip(replies) {
            match run.reply(&reply).ok()? {
                Next::Round(run, message) => {
                    runs.push(*run);
                    sent.push(message);
                }
                Next::Certified(message) => sent.push(message),
            }
        }
    }
    relay.finish(&sent).ok()
}

/// A description of 2 of 3, its seeds, and the data of two runs on it.
fn two(suite: Suite) -> (Vec<u8>, Vec<Key>, Vec<u8>, Vec<u8>) {
    let seeds: Vec<Key> = (1..=3).map(|i| [i; 32]).collect();
    let keys: Vec<_> = seeds.iter().map(|s| identity_key(s).unwrap()).collect();
    let d = describe(suite, false, 2, b"group", &keys);
    let data = |from: u8| (from..from + 20).find_map(|f| run(&d, &seeds, f)).unwrap();
    let (a, b) = (data(1), data(21));
    (d, seeds, a, b)
}

fn clear() -> (Vec<ClearSigner>, ClearGroup, ClearGroup) {
    let (d, seeds, a, b) = two(Suite::Clear65);
    let x = seeds[..2].iter().map(|s| ClearSigner::recover(s, &d, &a).unwrap()).collect();
    (x, ClearGroup::new(&d, &a).unwrap(), ClearGroup::new(&d, &b).unwrap())
}

#[test]
fn a_clear_commit_names_the_mode_of_its_handle() {
    let (x, c, _) = clear();
    for (offered, begun, next) in (0..8).map(|k| (k & 1, k >> 1 & 1, k >> 2)) {
        let ((o, h1), h2) =
            (x[0].offer(&[offered], &[1; 48]).unwrap(), x[1].offer(&[offered], &[2; 48]).unwrap().1);
        let q = ClearSession::begin(&c, begun, 3, &[h1, h2], &[[1; 32], [2; 32]], next).unwrap().1;
        let made = x[0].commit(o, &q[0], &[3; 48]);
        assert_eq!(made.as_ref().err(), (offered != begun).then_some(&Abort::Refused));
        if let Ok((_, _, value)) = made {
            assert_eq!(value[value.len() - 64..], x[0].offer(&[next], &[3; 48]).unwrap().1);
        }
    }
    for tail in [&[][..], &[4], &[0, 0]] {
        let ((o, h1), h2) = (x[0].offer(&[0], &[1; 48]).unwrap(), x[1].offer(&[0], &[2; 48]).unwrap().1);
        let q = ClearSession::begin(&c, 0, 3, &[h1, h2], &[[1; 32], [2; 32]], 0).unwrap().1;
        let request = [&q[0][..q[0].len() - 1], tail].concat();
        assert_eq!(x[0].commit(o, &request, &[3; 48]).err(), Some(Abort::Malformed));
    }
}

/// Two signers in mode 0 up to their Reveal requests.
fn revealing(x: &[ClearSigner], c: &ClearGroup) -> (ClearSession, Vec<ClearCommitted>, Vec<Vec<u8>>) {
    let (os, hs): (Vec<_>, Vec<_>) = x.iter().map(|p| p.offer(&[0], &[p.party() as u8; 48]).unwrap()).unzip();
    let (mut s, q) = ClearSession::begin(c, 0, 3, &hs, &[[5; 32], [6; 32]], 0).unwrap();
    let commit = |((p, o), q): ((&ClearSigner, _), &Vec<u8>)| p.commit(o, q, &[255; 48]).unwrap();
    let (states, values): (Vec<_>, Vec<_>) = x.iter().zip(os).zip(&q).map(commit).map(|r| (r.0, r.2)).unzip();
    s.committed(c, &values).unwrap();
    let q = s.reveal(c, b"", b"m", &[5; 32]).unwrap();
    (s, states, q)
}

#[test]
fn the_local_value_stays_the_one_that_the_peer_was_shown() {
    let (x, c, _) = clear();
    let (mut s, mut states, q) = revealing(&x, &c);
    let value = x[0]
        .reveal(x[0].read_reveal(states.remove(0), &q[0]).unwrap(), x[0].group().gid(), 3, b"", b"m")
        .unwrap()
        .1;
    for own in [1, 2] {
        let mut quiet = revealing(&x, &c).0;
        let end = quiet.pair_request(&c, own, &[], &[]).err();
        assert_eq!((end, quiet.suspects()), (Some(Abort::Nobody), own));
    }
    assert_eq!(s.pair_request(&c, 1, &q[1], &[0]).err(), Some(Abort::Party(1)));
    let mut shown = value.clone();
    *shown.last_mut().unwrap() ^= 1;
    let request = s.pair_request(&c, 1, &q[1], &shown).unwrap();
    assert_eq!(s.pair_request(&c, 1, &q[1], &value).err(), Some(Abort::Refused));
    assert_eq!(s.pair_request(&c, 1, &q[1], &shown).ok().as_ref(), Some(&request));
    let (pending, other) = x[1].read_pair(states.remove(0), &request).unwrap();
    let reply = x[1].reveal_and_sign(pending, x[1].group().gid(), 3, b"", b"m", &other).unwrap().1.unwrap();
    let peer = ClearSession::split_reply(&c, 2, &reply).unwrap().0;
    assert_eq!(s.revealed(&c, &[value, peer.clone()]).err(), Some(Abort::Refused));
    assert!(matches!(s.revealed(&c, &[shown, peer]), Ok(Judged::Passed(_))), "the twin");
}

#[test]
fn an_empty_reply_for_two_signers_is_silence() {
    let (_, c, _) = clear();
    assert_eq!(ClearSession::split_reply(&c, 2, &[]), Ok((vec![], vec![])));
    assert_eq!(ClearSession::split_reply(&c, 2, &[0]), Err(Abort::Party(2)));
    assert_eq!(OpenSession::split_reply(2, &[]), Ok((vec![], vec![])));
    assert_eq!(OpenSession::split_reply(2, &[0]), Err(Abort::Party(2)));
}

/// The verdict when party 2 complains falsely about party 1, on replies to Attest in rising order.
fn false_complaint(edit: impl Fn(&mut [Option<Vec<u8>>; 2])) -> (Parties, Parties) {
    let (x, c, _) = clear();
    let (mut s, states, q) = revealing(&x, &c);
    let reveal = |((p, o), q): ((&ClearSigner, _), &Vec<u8>)| {
        p.reveal(p.read_reveal(o, q).unwrap(), p.group().gid(), 3, b"", b"m")
    };
    let (states, values): (Vec<_>, Vec<_>) = x.iter().zip(states).zip(&q).map(|a| reveal(a).unwrap()).unzip();
    let Ok(Judged::Passed(q)) = s.revealed(&c, &values) else { panic!("no pick") };
    let (records, values): (Vec<_>, Vec<_>) =
        x.iter().zip(states).zip(&q).map(|((p, o), q)| p.sign(o, q)).unzip();
    let Ok(Judged::Disputed(d)) = s.signed(&c, &[values[0].clone().unwrap(), vec![1, 1, 0]]) else {
        panic!()
    };
    assert_eq!(d.pair(), [1, 2]);
    let said: Vec<_> =
        x.iter().zip(records).zip(d.requests()).map(|((p, r), q)| p.attest(r, &q, &[1; 32])).collect();
    let mut said = [0, 1].map(|e| Some(said[e].as_ref().unwrap().1.clone()));
    edit(&mut said);
    let Attested::Verdict(v) = d.attested(&c, said) else { panic!("claims differ") };
    (v.convicted, v.suspects)
}

#[test]
fn a_dispute_takes_replies_in_rising_order_and_empty_ones_as_silence() {
    assert_eq!(false_complaint(|_| ()), (2, 0));
    assert_eq!(false_complaint(|said| said[0] = Some(vec![])), (0, 1));
    assert_eq!(false_complaint(|said| said[0] = None), (0, 1));
    assert_eq!(false_complaint(|said| said[0] = Some(vec![0])), (1, 0));
}

/// Empties the value at a place if the step is the chosen one, after a note of silence on the other signer if asked.
fn hush(values: &mut [Vec<u8>], step: u8, chosen: (u8, usize, bool), mut note: impl FnMut(Parties)) {
    if step == chosen.0 {
        values[chosen.1].clear();
        if chosen.2 {
            note(if chosen.1 == 0 { 4 } else { 2 });
        }
    }
}

/// Each step, place and note of silence, with the suspects that are due among the signers 2 and 3.
fn silences(steps: u8) -> Vec<((u8, usize, bool), Parties)> {
    let one = |k: u8| ((k / 4, usize::from(k & 1), k & 2 != 0), if k & 2 != 0 { 6 } else { 2 << (k & 1) });
    (0..4 * steps).map(one).collect()
}

#[test]
fn an_empty_value_is_silence_at_each_step_of_the_open_form() {
    let (d, seeds, a, _) = two(Suite::Open65);
    let (g, x) = (group(&d, &a).unwrap(), [1, 2].map(|i| Signer::recover(&seeds[i], &d, &a).unwrap()));
    for (chosen, suspects) in silences(3) {
        let (os, hs): (Vec<_>, Vec<_>) =
            x.iter().map(|p| p.open_offer(&[p.party() as u8; 48]).unwrap()).unzip();
        let (mut s, q) = OpenSession::begin(&g, 6, &hs, &[[1; 32], [2; 32]]).unwrap();
        let run = || {
            let made = x.iter().zip(os).zip(&q).map(|((p, o), q)| p.open_commit(o, q, &[9; 48]).unwrap());
            let (states, mut v): (Vec<_>, Vec<_>) = made.map(|r| (r.0, r.2)).unzip();
            hush(&mut v, 0, chosen, |set| s.silent(set));
            s.committed(&g, &v)?;
            let q = s.reveal(&g, b"", b"m", &[3; 32])?;
            let read = x.iter().zip(states).zip(&q).map(|((p, c), q)| (p, p.read_open_reveal(c, q).unwrap()));
            let (states, mut v): (Vec<_>, Vec<_>) =
                read.map(|(p, r)| p.open_reveal(r, p.group().gid(), 6, b"", b"m").unwrap()).unzip();
            hush(&mut v, 1, chosen, |set| s.silent(set));
            let q = s.revealed(&g, &v)?;
            let mut v: Vec<_> =
                x.iter().zip(states).zip(&q).map(|((p, r), q)| p.open_sign(r, q).unwrap()).collect();
            hush(&mut v, 2, chosen, |set| s.silent(set));
            s.signed(&g, &v)
        };
        assert_eq!((run().err(), s.suspects()), (Some(Abort::Nobody), suspects), "{chosen:?}");
    }
    for own in [2, 3] {
        let (os, hs): (Vec<_>, Vec<_>) =
            x.iter().map(|p| p.open_offer(&[p.party() as u8; 48]).unwrap()).unzip();
        let (mut s, q) = OpenSession::begin(&g, 6, &hs, &[[1; 32], [2; 32]]).unwrap();
        let v: Vec<_> =
            x.iter().zip(os).zip(&q).map(|((p, o), q)| p.open_commit(o, q, &[9; 48]).unwrap().2).collect();
        s.committed(&g, &v).unwrap();
        assert_eq!((s.request_pair(&g, own, &[], &[]).err(), s.suspects()), (Some(Abort::Refused), 0));
        s.reveal(&g, b"", b"m", &[3; 32]).unwrap();
        assert_eq!((s.request_pair(&g, own, &[], &[0]).err(), s.suspects()), (Some(Abort::Party(own)), 0));
        assert_eq!((s.request_pair(&g, 1, &[], &[]).err(), s.suspects()), (Some(Abort::Refused), 0));
        assert_eq!(
            (s.request_pair(&g, own, &[], &[]).err(), s.suspects()),
            (Some(Abort::Nobody), 1 << (own - 1))
        );
    }
}

#[test]
fn an_empty_value_is_silence_at_each_step_of_the_clear_form() {
    let (d, seeds, a, _) = two(Suite::Clear65);
    let (c, x) =
        (ClearGroup::new(&d, &a).unwrap(), [1, 2].map(|i| ClearSigner::recover(&seeds[i], &d, &a).unwrap()));
    for (chosen, suspects) in silences(4) {
        // Some sessions want no response, so the case at Respond takes the first that does.
        let ended = (0..40).find_map(|n| {
            let offer = |p: &ClearSigner| p.offer(&[1], &[p.party() as u8 + 3 * n; 48]).unwrap();
            let (os, hs): (Vec<_>, Vec<_>) = x.iter().map(offer).unzip();
            let (mut s, q) = ClearSession::begin(&c, 1, 6, &hs, &[[1; 32], [2; 32]], 1).unwrap();
            let run = || {
                let made = x.iter().zip(os).zip(&q).map(|((p, o), q)| p.commit(o, q, &[255; 48]).unwrap());
                let (states, mut v): (Vec<_>, Vec<_>) = made.map(|r| (r.0, r.2)).unzip();
                hush(&mut v, 0, chosen, |set| s.silent(set));
                s.committed(&c, &v)?;
                let q = s.reveal(&c, b"", b"m", &[3; 32])?;
                let read = x.iter().zip(states).zip(&q).map(|((p, o), q)| (p, p.read_reveal(o, q).unwrap()));
                let (states, mut v): (Vec<_>, Vec<_>) =
                    read.map(|(p, r)| p.reveal(r, p.group().gid(), 6, b"", b"m").unwrap()).unzip();
                hush(&mut v, 1, chosen, |set| s.silent(set));
                let Judged::Passed(q) = s.revealed(&c, &v)? else { panic!("a dispute") };
                let signed = x.iter().zip(states).zip(&q).map(|((p, r), q)| p.sign(r, q));
                let (records, mut v): (Vec<_>, Vec<_>) = signed.map(|r| (r.0, r.1.unwrap())).unzip();
                hush(&mut v, 2, chosen, |set| s.silent(set));
                s.signed(&c, &v)?;
                let Some(q) = s.want() else { return Ok(()) };
                let answers = x.iter().zip(records).zip(&q).map(|((p, r), q)| p.respond(r, q).1.unwrap());
                let mut v: Vec<_> = answers.collect();
                hush(&mut v, 3, chosen, |set| s.silent(set));
                s.responded(&c, &v).map(drop)
            };
            run().err().map(|end| (end, s.suspects())).filter(|e| e.1 != 0)
        });
        assert_eq!(ended, Some((Abort::Nobody, suspects)), "{chosen:?}");
    }
}

#[test]
fn an_attempt_needs_each_response_and_all_that_abstain_most_are_suspects() {
    let (d, _, a, _) = two(Suite::Open65);
    let mut s =
        OpenSession::begin(&group(&d, &a).unwrap(), 3, &[vec![1; 64], vec![2; 64]], &[[0; 32]; 2]).unwrap().0;
    (s.records[0].codes, s.records[1].codes) = (vec![3, 1, 1], vec![1, 3, 1]);
    assert_eq!(([0, 1, 2].map(|m| s.answered(m)), s.abstainers()), ([false, false, true], 3));
}
