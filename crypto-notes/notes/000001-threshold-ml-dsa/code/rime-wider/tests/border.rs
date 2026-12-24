//! Slips of a host and of the transport: late, repeated and misfiled messages name nobody and use no state up.
#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

use demo::ran;
use harness::Meter;
use harness::seed::{Seeds, fixed};
use rime_wider::{
    Abort, Committed, Flagged, Group, HEAD, Heard, KeyGen, LONG_HEAD, Next, Relay, Revealed, Row, Session,
    Signer, check_record, deal, describe, enrol, parts,
};

fn row() -> Row {
    Row::find_form(2, 3, 10, 0, false).unwrap()
}

/// A session of parties 1 to 3 that reaches Respond, played again to any step: its requests and its replies.
struct Played {
    number: u64,
    requests: Vec<Vec<u8>>,
    replies: Vec<Vec<Vec<u8>>>,
}

/// The length of the head of the request and of the replies of each step.
const ASKED: [usize; 4] = [0, HEAD, LONG_HEAD, LONG_HEAD];
const ANSWERED: [usize; 4] = [HEAD, LONG_HEAD, LONG_HEAD, LONG_HEAD];

fn name(number: u64) -> [u8; 16] {
    fixed("border/name", number)
}

fn committed(g: &Group, p: &Signer, number: u64) -> (Committed, Vec<u8>) {
    let fresh = fixed("border/fresh", 100 * number + u64::from(p.party()));
    p.on_commit(&Session::ask(g, &name(number)), &fresh).unwrap()
}

impl Played {
    fn revealed(&self, g: &Group, p: &Signer) -> (Revealed, Vec<u8>) {
        ran(p.on_reveal(committed(g, p, self.number).0, &self.requests[1], b"", b"m")).unwrap()
    }

    fn flagged(&self, g: &Group, p: &Signer) -> (Flagged, Vec<u8>) {
        ran(p.on_flag(self.revealed(g, p).0, &self.requests[2])).unwrap()
    }

    /// The coordinator before it takes the replies of step k, from 1 to 3.
    fn desk(&self, g: &Group, k: usize) -> Session {
        let mut s = Session::committed(g, 0b111, &name(self.number), &self.replies[0]).unwrap();
        s.reveal(g, b"", b"m").unwrap();
        if k > 1 {
            s.revealed(g, &self.replies[1]).unwrap();
        }
        if k > 2 {
            s.flagged(g, &self.replies[2]).unwrap();
        }
        s
    }

    /// The coordinator's refusal, or None, of these values at step k, and then of the session's own values.
    fn take(&self, g: &Group, k: usize, values: &[Vec<u8>]) -> [Option<Abort>; 2] {
        if k == 0 {
            return [Session::committed(g, 0b111, &name(self.number), values).err(), None];
        }
        let mut s = self.desk(g, k);
        [values, &self.replies[k]].map(|v| match k {
            1 => s.revealed(g, v).err(),
            2 => s.flagged(g, v).err(),
            _ => s.responded(g, v).err(),
        })
    }

    fn play(g: &Group, parties: &[Signer], number: u64) -> Option<Played> {
        let each = |f: &dyn Fn(&Signer) -> Vec<u8>| parties[..3].iter().map(f).collect::<Vec<_>>();
        let mut x = Played { number, requests: vec![Session::ask(g, &name(number))], replies: Vec::new() };
        x.replies.push(each(&|p| committed(g, p, number).1));
        let mut s = Session::committed(g, 0b111, &name(number), &x.replies[0]).unwrap();
        x.requests.push(s.reveal(g, b"", b"m").unwrap());
        x.replies.push(each(&|p| x.revealed(g, p).1));
        x.requests.push(s.revealed(g, &x.replies[1]).unwrap());
        x.replies.push(each(&|p| x.flagged(g, p).1));
        x.requests.push(s.flagged(g, &x.replies[2]).unwrap()?);
        x.replies.push(each(&|p| ran(p.on_respond(x.flagged(g, p).0, &x.requests[3])).unwrap()));
        Some(x)
    }
}

fn two() -> (Group, Vec<Signer>, Played, Played) {
    let (g, parties) = demo::keygen_dealt(&mut Meter::new(10), &row(), Seeds::Fixed("border"), 0).unwrap();
    let mut played = (0..80).filter_map(|number| Played::play(&g, &parties, number));
    let (a, b) = (played.next().unwrap(), played.next().unwrap());
    drop(played);
    (g, parties, a, b)
}

#[test]
fn a_reply_of_another_session_step_or_sender_names_nobody_and_changes_nothing() {
    let (g, _, a, b) = two();
    let nobody = [Some(Abort::Nobody), None];
    for k in 0..4 {
        for place in 0..3 {
            let with = |value: &Vec<u8>| {
                let mut values = b.replies[k].clone();
                values[place] = value.clone();
                b.take(&g, k, &values)
            };
            assert_eq!(with(&a.replies[k][place]), nobody, "the other session, step {k}");
            assert_eq!(with(&b.replies[(k + 1) % 4][place]), nobody, "the next step, step {k}");
            assert_eq!(with(&b.replies[(k + 3) % 4][place]), nobody, "the last step, step {k}");
            assert_eq!(with(&b.replies[k][(place + 1) % 3]), nobody, "another sender, step {k}");
            for at in 0..ANSWERED[k] {
                let mut other = b.replies[k][place].clone();
                other[at] ^= 1;
                assert_eq!(with(&other), nobody, "byte {at}, step {k}");
            }
            // For contrast: under the right head a value of another length names its sender.
            let named = Some(Abort::Party(place as u16 + 1));
            assert_eq!(with(&[&b.replies[k][place][..], &[0]].concat())[0], named);
            assert_eq!(with(&b.replies[k][place][..ANSWERED[k]].to_vec())[0], named);
            assert_eq!(
                with(&b.replies[k][place][..ANSWERED[k] - 1].to_vec()),
                nobody,
                "a cut head, step {k}"
            );
            let other = a.replies[k][place][..ANSWERED[k]].to_vec();
            assert_eq!(with(&other), nobody, "another bare head, step {k}");
        }
        assert_eq!(b.take(&g, k, &b.replies[k])[0], None, "the control, step {k}");
    }
    // Each byte of the name counts.
    for at in 0..16 {
        let mut other = name(b.number);
        other[at] ^= 1;
        assert_eq!(
            Session::committed(&g, 0b111, &other, &b.replies[0]).err(),
            Some(Abort::Nobody),
            "byte {at}"
        );
    }
    // The late seed under the head of the new session, as in a form without heads, names its honest sender.
    let mut values = b.replies[1].clone();
    values[1][LONG_HEAD..].copy_from_slice(&a.replies[1][1][LONG_HEAD..]);
    assert_eq!(b.take(&g, 1, &values)[0], Some(Abort::Party(2)));
}

/// A cheater who signs in two sessions can search for identifiers that agree in their first bytes.
#[test]
fn a_late_message_under_a_head_that_agrees_in_part_names_nobody_and_uses_no_state_up() {
    let (g, parties, a, b) = two();
    let joined = |own: &[u8], late: &[u8], agree: usize| [&own[..agree], &late[agree..]].concat();
    for agree in [3 + 16, 3 + 32, 3 + 48] {
        for k in 1..4 {
            let mut values = b.replies[k].clone();
            values[1] = joined(&b.replies[k][1], &a.replies[k][1], agree);
            assert_eq!(b.take(&g, k, &values), [Some(Abort::Nobody), None], "step {k}, {agree} bytes");
        }
        let p = &parties[0];
        let r = back(p.on_flag(b.revealed(&g, p).0, &joined(&b.requests[2], &a.requests[2], agree)));
        let f = ran(p.on_flag(r, &b.requests[2])).unwrap().0;
        let f = back(p.on_respond(f, &joined(&b.requests[3], &a.requests[3], agree)));
        assert_eq!(ran(p.on_respond(f, &b.requests[3])).unwrap(), b.replies[3][0]);
    }
    // For contrast: under the whole head the late seed is read, and names its sender.
    let mut values = b.replies[1].clone();
    values[1] = joined(&b.replies[1][1], &a.replies[1][1], 3 + 64);
    assert_eq!(b.take(&g, 1, &values)[0], Some(Abort::Party(2)));
}

/// The state that comes back with a refusal.
fn back<S, T>(heard: Result<Heard<S, T>, Abort>) -> S {
    match heard {
        Ok(Heard::Back(state, Abort::Refused)) => state,
        _ => panic!("the state must come back"),
    }
}

#[test]
fn a_request_of_another_session_or_step_gives_the_state_back() {
    let (g, parties, a, b) = two();
    let p = &parties[0];
    let others = |k: usize| {
        let mut out =
            vec![a.requests[k].clone(), b.requests[k - 1].clone(), b.requests[k % 3 + 1].clone(), Vec::new()];
        for at in 0..ASKED[k] {
            out.push(b.requests[k].clone());
            out.last_mut().unwrap()[at] ^= 1;
        }
        out
    };
    let mut c = committed(&g, p, b.number).0;
    for other in others(1) {
        c = back(p.on_reveal(c, &other, b"", b"m"));
    }
    assert_eq!(c.awaits()[..], b.requests[1][..HEAD]);
    let (mut r, out) = ran(p.on_reveal(c, &b.requests[1], b"", b"m")).unwrap();
    assert_eq!(out, b.replies[1][0]);
    for other in others(2) {
        r = back(p.on_flag(r, &other));
    }
    assert_eq!(r.awaits()[..], b.requests[2][..LONG_HEAD]);
    let (mut f, out) = ran(p.on_flag(r, &b.requests[2])).unwrap();
    assert_eq!(out, b.replies[2][0]);
    for other in others(3) {
        f = back(p.on_respond(f, &other));
    }
    assert_eq!(f.awaits()[..], b.requests[3][..LONG_HEAD]);
    assert_eq!(ran(p.on_respond(f, &b.requests[3])).unwrap(), b.replies[3][0]);
}

#[test]
fn a_repeated_commit_or_another_signer_uses_no_state_up() {
    let (g, parties, a, _) = two();
    let (p, other) = (&parties[2], &parties[0]);
    // The request of Commit comes twice, and the request of Reveal lists the first state alone.
    let second = p.on_commit(&a.requests[0], &[9; 48]).unwrap().0;
    let second = back(p.on_reveal(second, &a.requests[1], b"", b"m"));
    assert_eq!(second.awaits()[..], a.requests[1][..HEAD]);
    let short = &a.requests[1][..HEAD + 8 + 64 * 3 - 1];
    let c = back(p.on_reveal(committed(&g, p, a.number).0, short, b"", b"m"));
    let c = back(other.on_reveal(c, &a.requests[1], b"", b"m"));
    let r = back(other.on_flag(ran(p.on_reveal(c, &a.requests[1], b"", b"m")).unwrap().0, &a.requests[2]));
    let f = back(other.on_respond(ran(p.on_flag(r, &a.requests[2])).unwrap().0, &a.requests[3]));
    assert_eq!(ran(p.on_respond(f, &a.requests[3])).unwrap(), a.replies[3][2]);
}

#[test]
fn a_digest_that_a_peer_plants_uses_no_state_up() {
    let (g, parties, a, _) = two();
    // Party 1 holds a second state under the name, and party 4 is outside the set. Cheaters list the digests of both
    // as their own, at each place but the first.
    for (first, other) in [(1, 2), (2, 1)] {
        let (second, out) = parties[0].on_commit(&a.requests[0], &[9; 48]).unwrap();
        let (spare, far) = parties[3].on_commit(&a.requests[0], &[8; 48]).unwrap();
        let mut values = a.replies[0].clone();
        values[first][HEAD..HEAD + 64].copy_from_slice(&out[HEAD..HEAD + 64]);
        values[other][HEAD..HEAD + 64].copy_from_slice(&far[HEAD..HEAD + 64]);
        let mut s = Session::committed(&g, 0b111, &name(a.number), &values).unwrap();
        let request = s.reveal(&g, b"", b"m").unwrap();
        back(parties[0].on_reveal(second, &request, b"", b"m"));
        back(parties[3].on_reveal(spare, &request, b"", b"m"));
        // Control: the state that the request lists at the own place is taken.
        assert!(
            ran(parties[0].on_reveal(committed(&g, &parties[0], a.number).0, &request, b"", b"m")).is_ok()
        );
    }
    // A set with the party at a place past the T digests, and one that lacks it while its digest stands in the list.
    let p = &parties[2];
    for set in [0b111 << 1, 0b11011u64] {
        let mut request = a.requests[1].clone();
        request[HEAD..HEAD + 8].copy_from_slice(&set.to_le_bytes());
        back(p.on_reveal(committed(&g, p, a.number).0, &request, b"", b"m"));
    }
    let (c, out) = parties[3].on_commit(&a.requests[0], &[7; 48]).unwrap();
    let mut request = a.requests[1].clone();
    request[HEAD..HEAD + 8].copy_from_slice(&0b1111u64.to_le_bytes());
    request[HEAD + 8 + 64 * 3..HEAD + 8 + 64 * 4].copy_from_slice(&out[HEAD..HEAD + 64]);
    back(parties[3].on_reveal(c, &request, b"", b"m"));
}

#[test]
fn a_session_goes_on_after_it_has_named_a_cheater() {
    let (g, parties, ..) = two();
    for x in (0..40).filter_map(|number| Played::play(&g, &parties, number)) {
        let mut values = x.replies[2].clone();
        values[2][LONG_HEAD + 1] |= 128;
        let mut s = x.desk(&g, 2);
        assert_eq!(s.flagged(&g, &values).err(), Some(Abort::Party(3)));
        assert_eq!(s.flagged(&g, &x.replies[2]).unwrap().unwrap(), x.requests[3]);
        assert_eq!(s.responded(&g, &x.replies[3]), x.desk(&g, 3).responded(&g, &x.replies[3]));
    }
}

#[test]
fn two_sessions_under_one_name_are_told_apart_from_reveal_on() {
    let (g, parties, a, _) = two();
    // A second coordinator copies the name. Its commitments differ, and so do the heads from the seeds on.
    let ask = Session::ask(&g, &name(a.number));
    let commit = |p: &Signer| p.on_commit(&ask, &fixed("border/copy", u64::from(p.party()))).unwrap();
    let (states, values): (Vec<_>, Vec<_>) = parties[..3].iter().map(commit).unzip();
    let mut s = Session::committed(&g, 0b111, &name(a.number), &values).unwrap();
    let request = s.reveal(&g, b"", b"m").unwrap();
    let reveal = |(p, c): (&Signer, _)| ran(p.on_reveal(c, &request, b"", b"m")).unwrap();
    let (mut states, seeds): (Vec<_>, Vec<_>) = parties.iter().zip(states).map(reveal).unzip();
    let mut values = a.replies[1].clone();
    values[2] = seeds[2].clone();
    assert_eq!(a.take(&g, 1, &values), [Some(Abort::Nobody), None]);
    let state = back(parties[0].on_flag(states.remove(0), &a.requests[2]));
    assert!(ran(parties[0].on_flag(state, &s.revealed(&g, &seeds).unwrap())).is_ok());
}

#[test]
fn a_party_of_another_key_or_message_is_named_by_nobody() {
    let (g, parties, a, _) = two();
    let (h, strangers) = demo::keygen_dealt(&mut Meter::new(10), &row(), Seeds::Fixed("border"), 1).unwrap();
    assert_ne!(g.id(), h.id());
    assert_eq!(strangers[0].on_commit(&a.requests[0], &[1; 48]).err(), Some(Abort::Refused));
    assert!(parties[0].on_commit(&a.requests[0], &[1; 48]).is_ok());
    // A signer whose application approves another message answers under another head.
    let c = committed(&g, &parties[1], a.number).0;
    let mut values = a.replies[1].clone();
    values[1] = ran(parties[1].on_reveal(c, &a.requests[1], b"", b"other")).unwrap().1;
    assert_eq!(a.take(&g, 1, &values), [Some(Abort::Nobody), None]);
}

/// The replies of a run of key generation, as far as it goes.
fn replies(seeds: &[[u8; 64]], description: &[u8], run: u64) -> Vec<Vec<u8>> {
    let start = |i: usize| {
        KeyGen::start(&seeds[i], i as u16 + 1, description, &fixed("border/run", 100 * run + i as u64))
            .unwrap()
    };
    let (mut runs, mut entries): (Vec<_>, Vec<_>) = (0..10).map(start).unzip();
    let (mut relay, mut out) = (Relay::new(description).unwrap(), Vec::new());
    while runs.len() == 10 {
        out.push(relay.round(&entries).unwrap());
        let step = |k: KeyGen| match ran(k.on_reply(out.last().unwrap())) {
            Ok(Next::Send(k, entry)) => Some((*k, entry)),
            _ => None,
        };
        (runs, entries) = runs.into_iter().filter_map(step).unzip();
    }
    out
}

#[test]
fn a_late_or_repeated_reply_of_key_generation_names_nobody_and_uses_no_run_up() {
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| fixed("border/party", i)).collect();
    let description = describe(&row(), &seeds.iter().map(enrol).collect::<Vec<_>>()).unwrap();
    let found = (0..8).find_map(|run| {
        let start = |i: usize| {
            KeyGen::start(&seeds[i], i as u16 + 1, &description, &fixed("border/run", 100 * run + i as u64))
                .unwrap()
        };
        let (mut runs, mut entries): (Vec<_>, Vec<_>) = (0..10).map(start).unzip();
        let (mut relay, mut earlier) = (Relay::new(&description).unwrap(), vec![Vec::new()]);
        // The replies of another run on the same description.
        let other_run = replies(&seeds, &description, 50 + run);
        for round in 1..9 {
            let reply = relay.round(&entries).unwrap();
            let mut false_last = reply.clone();
            *false_last.last_mut().unwrap() ^= 1;
            let (mut next, mut done) = (Vec::new(), Vec::new());
            for mut k in runs {
                // Each earlier reply and the reply of another run come first, and name nobody.
                for other in earlier.iter().chain(other_run.get(round - 1)) {
                    k = match k.on_reply(other) {
                        Ok(Heard::Back(k, Abort::Malformed | Abort::Nobody)) => *k,
                        _ => panic!("round {round}: the run must come back"),
                    };
                }
                // Nor does a broken signature, which can be that of a late entry.
                k = match k.on_reply(&false_last) {
                    Ok(Heard::Back(k, Abort::Nobody)) => *k,
                    _ => panic!("round {round}: the run must come back with its reason"),
                };
                match ran(k.on_reply(&reply)).ok()? {
                    Next::Send(k, entry) => next.push((*k, entry)),
                    Next::Done(p, record, certificate) => done.push((p, record, certificate)),
                }
            }
            if round == 8 {
                return Some(done);
            }
            (runs, entries) = next.into_iter().unzip();
            earlier.push(reply);
        }
        None
    });
    let done = found.expect("a run that passes the key check");
    assert_eq!(done.len(), 10);
    assert!(check_record(&description, &done[0].1, &done[0].2).is_ok());
}

#[test]
fn load_refuses_a_list_of_enrolments_that_is_split_or_ordered_otherwise() {
    let seeds: Vec<[u8; 64]> = (1..=10).map(|i| [i; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(enrol).collect();
    let mut split = keys.clone();
    (split[0], split[1], split[2]) = (keys[..2].concat(), keys[2].clone(), Vec::new());
    let mut turned = keys.clone();
    turned.swap(0, 1);
    let (record, parcels) = deal(&row(), &keys, &[1; 64]).unwrap();
    let g = Group::read(&record).unwrap();
    for (list, want) in [(&keys, None), (&split, Some(Abort::Refused)), (&turned, Some(Abort::Refused))] {
        assert_eq!(Signer::load(&row(), &seeds[3], 4, &record, list, &parcels[3]).err(), want);
        assert_eq!(parts::load(g.row(), &seeds[3], 4, &record, list, &parcels[3]).err(), want);
        assert_eq!(
            parts::load_checking(&row(), &seeds[3], 4, &record, list, &parcels[3], &[0b1011]).err(),
            want
        );
    }
}

#[test]
fn a_party_checked_on_one_set_answers_no_state_of_another() {
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| fixed("border/only", i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(enrol).collect();
    let (record, parcels) = deal(&row(), &keys, &[2; 64]).unwrap();
    let load = |i: usize| Signer::load(&row(), &seeds[i], i as u16 + 1, &record, &keys, &parcels[i]).unwrap();
    let whole: Vec<Signer> = (0..3).map(load).collect();
    let g = whole[0].group();
    let x = (0..80).find_map(|number| Played::play(g, &whole, number)).unwrap();
    for (set, want) in [(0b1011, Some(Abort::Refused)), (0b111, None)] {
        let p = parts::load_checking(&row(), &seeds[0], 1, &record, &keys, &parcels[0], &[set]).unwrap();
        assert_eq!(ran(p.on_respond(x.flagged(g, &whole[0]).0, &x.requests[3])).err(), want);
    }
}
