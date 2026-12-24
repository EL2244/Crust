//! What the steps ask of the heap, and what they leave in freed blocks.
#![allow(clippy::result_large_err)]
mod common;
#[path = "support/watch.rs"]
mod watch;

use common::Keys;
use common::world::{LEAD, ids};
use harness::Meter;
use harness::seed::Seeds;
use rime_earned::units::session;
use rime_earned::{Abort, Coordinator, File, Flagged, Process, Row, Stop};
use watch::*;

#[test]
fn a_panic_under_the_watch_keeps_its_message() {
    // The thread ends with the watch on. It is a thread of its own, so that no other test inherits the watch.
    let failing = || {
        drop(std::hint::black_box(vec![1u8; 64]));
        panic!("the step fails")
    };
    let end = std::thread::spawn(move || watched(failing)).join();
    assert_eq!(end.unwrap_err().downcast_ref(), Some(&"the step fails"));
}

fn went<T, S>(x: Result<T, Stop<S>>) -> T {
    x.unwrap_or_else(|_| panic!("the step goes on"))
}
/// Runs a step of all signers, and adds what the first one frees or leaves in dead frames.
fn step<A, B>(states: Vec<A>, freed: &mut Vec<u8>, mut call: impl FnMut(usize, A) -> B) -> Vec<B> {
    let mut out = Vec::new();
    for (i, s) in states.into_iter().enumerate() {
        let (x, more) = searched(|| call(i, s));
        freed.extend(if i == 0 { more } else { Vec::new() });
        out.push(x);
    }
    out
}
/// The first signer of a set after Sign, with a flag and a credit: its process, its state, the flagged attempt, all
/// that key generation freed and that it freed from its load on, and its secrets.
fn flagged(number: u8) -> (Process, Flagged, u16, Vec<u8>, Secrets) {
    let (row, seeds) = (Row::find(number).unwrap(), Seeds::Run(3));
    // This meter runs all parties on the calling thread. Row 205 takes a deal, and row 206 a run.
    let meter = &mut Meter::new(row.parties()).with_threaded_parties();
    let make = if number == 205 { Keys::make } else { Keys::with_no_dealer };
    let (keys, _, mut freed) = watched(|| make(meter, number, seeds, 1).unwrap());
    let (g, set) = (keys.group(), (1 << row.threshold()) - 1);
    let (gid, file) = (*g.gid(), File::install(&g, &common::files::stored()).unwrap());
    let c = Coordinator::new(keys.group(), File::install(&g, &common::files::stored()).unwrap()).unwrap();
    let mut p = step(ids(set), &mut freed, |_, i| {
        let mut p = Process::new(&[i as u8; 32], &[0; 32]);
        p.admit(&LEAD);
        assert!(p.take_up(keys.signer(i), 5));
        p
    });
    for n in 1.. {
        let (seed, fresh) = (seeds.get::<32>("session", 0, n), seeds.get::<48>("fresh", 0, n));
        let ((s, r), more) = searched(|| c.begin(set, &seed).unwrap());
        freed.extend(more);
        let done = step(ids(set), &mut freed, |i, _| p[i].commit(&LEAD, &fresh, &r[i]).unwrap());
        let (states, replies): (Vec<_>, Vec<_>) = done.into_iter().unzip();
        let ((s, r), more) = searched(|| s.committed(&c, &replies).unwrap());
        freed.extend(more);
        let done = step(states, &mut freed, |i, x| went(x.open(&mut p[i], &LEAD, &file, set, &r[i])));
        let (states, replies): (Vec<_>, Vec<_>) = done.into_iter().unzip();
        let (mut secrets, rest) = (session::of_opened(&states[0]), session::rest(&states[0]));
        let ((s, r), more) = searched(|| s.opened(&c, &replies).unwrap());
        freed.extend(more);
        let done = step(states, &mut freed, |i, x| went(x.refine(&p[i], &LEAD, &file, &r[i])));
        let (states, replies): (Vec<_>, Vec<_>) = done.into_iter().unzip();
        let ((s, r), more) = searched(|| s.refined(&c, &replies).unwrap().reveal(&c, b"", b"m").unwrap());
        freed.extend(more);
        let done = step(states, &mut freed, |i, x| went(x.reveal(&p[i], &LEAD, &gid, b"", b"m", &r[i])));
        let (states, replies): (Vec<_>, Vec<_>) = done.into_iter().unzip();
        let (r, more) = searched(|| s.revealed(&c, &replies).unwrap().1);
        freed.extend(more);
        let x = step(states, &mut freed, |i, x| went(x.sign(&p[i], &LEAD, &r[i])).0).remove(0);
        let (Some((j, short, more)), true) = (session::of_flagged(&x), n > 1) else { continue };
        let [own, pair] = session::keys(p[0].signer(&gid).unwrap(), row.first_party() + 1);
        secrets.extend(more);
        secrets.extend([("seed of the session", seed.to_vec()), ("fresh bytes", fresh.to_vec())]);
        secrets.extend([("shift of the rest", session::shift_of(&rest, &short)), ("own key", own)]);
        secrets.extend((row.threshold() < row.parties()).then_some(("pair key", pair)));
        secrets.extend(session::mask(&x, p[0].signer(&gid).unwrap(), row.first_party() + 1, j));
        secrets.extend(session::stored(p[0].signer(&gid).unwrap()));
        secrets.push(("check value", rime_earned::plays::kept_check(&p[0]).to_vec()));
        return (p.remove(0), x, j, freed, secrets);
    }
    unreachable!()
}
fn ask(x: &Flagged, list: &[u8]) -> Vec<u8> {
    [&[6], &x.handle()[..], &[0; 8], list].concat()
}

#[test]
fn a_long_list_waits_and_is_not_stored() {
    on_a_deep_stack(|| {
        let (mut p, x, ..) = flagged(201);
        let request = ask(&x, &vec![0; 1 << 22]);
        let (result, largest, _) = watched(|| x.respond(&mut p, &LEAD, &request));
        let Err(Stop::Wait(x, _)) = result else { panic!("a wait") };
        // The hash of the wait copies the request once, and no list is built.
        assert!(largest < request.len() + 64, "{largest} bytes");
        let odd = ask(&x, &[0]);
        assert!(matches!(x.respond(&mut p, &LEAD, &odd), Err(Stop::Ended(Abort::Malformed))));
        // The watch sees a request of that size.
        assert_eq!(watched(|| std::hint::black_box(request.clone())).1, request.len());
    });
}

#[test]
fn keys_rests_nonces_their_bits_and_shifts_are_in_no_freed_block() {
    on_a_deep_stack(|| {
        for &row in common::SMALL {
            let (mut p, x, j, mut freed, secrets) = flagged(row);
            let request = ask(&x, &j.to_le_bytes());
            freed.extend(searched(|| drop(went(x.respond(&mut p, &LEAD, &request)))).1);
            freed.extend(watched(|| drop(p)).2);
            assert_eq!(found(&freed, &secrets), None, "row {row}");
            for x in &secrets {
                let dropped = watched(|| drop(std::hint::black_box(x.1.clone()))).2;
                assert!(found(&dropped, &secrets).is_some());
            }
        }
    });
}

/// An opening is secret until it leaves. A run that makes it and is then dropped, as on a mark that stands, frees no copy.
#[test]
fn an_opening_that_does_not_leave_is_in_no_freed_block() {
    use common::pieces::{holders, start, step};
    on_a_deep_stack(|| {
        let sixth = || {
            let mut parties = holders(&Row::find(204).unwrap(), Seeds::Run(3)).unwrap();
            let go = |(i, p)| start(p, &Seeds::Run(3).get("run", i, 0)).unwrap();
            let mut sent: Vec<_> = parties.iter_mut().enumerate().map(go).collect();
            for _ in 1..6 {
                sent = parties.iter_mut().map(|p| step(p, &sent.concat(), 1).unwrap()).collect();
            }
            (parties.swap_remove(1), sent.concat())
        };
        let (mut p, reply) = sixth();
        let run = p.run.take().unwrap();
        let freed = watched(|| drop(run.reply(&reply).unwrap())).2;
        let entry = step(&mut sixth().0, &reply, 1).unwrap();
        let image = mldsa::encode::unpack(&entry, 0, 23);
        let words = image[..8].iter().flat_map(|v| v.to_le_bytes()).collect();
        let secrets: Secrets = vec![("words", words), ("bytes", entry[0..][..24].to_vec())];
        assert_eq!(found(&freed, &secrets), None);
        for x in &secrets {
            let dropped = watched(|| drop(std::hint::black_box(x.1.clone()))).2;
            assert_eq!(found(&dropped, &secrets), Some(x.0));
        }
    });
}

/// A message of a fixed set is held until its mark is written. A run that makes it and is then dropped frees no part of it.
#[test]
fn a_message_that_does_not_leave_is_in_no_freed_block() {
    use common::fixed::{holders, sample, step};
    use rime_earned::fixed_set::{KeyGen, Next, Pending, Relay};
    fn pending(round: usize) -> (Pending, Vec<u8>) {
        let mut parties = holders(&Row::find(201).unwrap(), Seeds::Run(4)).unwrap();
        let fresh = |i| Seeds::Run(4).get("run", i, 0);
        if round == 1 {
            let (x, _, freed) =
                watched(|| KeyGen::start(&parties[0].seed, &parties[0].description, &fresh(0)));
            return (x.unwrap(), freed);
        }
        let mut relay = Relay::new(&parties[0].description).unwrap();
        let mut sent: Vec<_> =
            parties.iter_mut().enumerate().map(|(i, p)| p.start(&fresh(i)).unwrap()).collect();
        for _ in 2..round {
            let replies = relay.round(&sent).unwrap();
            sent = parties.iter_mut().zip(&replies).map(|(p, r)| step(p, r, 1).unwrap()).collect();
        }
        let (run, reply) = (parties[0].run.take().unwrap(), relay.round(&sent).unwrap().remove(0));
        let (x, _, freed) = watched(|| {
            let mut next = run.reply(&reply).unwrap();
            loop {
                match next {
                    Next::Check(search) => next = sample(*search, 1).unwrap(),
                    Next::Round(x) => return *x,
                    Next::Certified(_) => panic!("a round"),
                }
            }
        });
        (x, freed)
    }
    on_a_deep_stack(|| {
        for round in 1..5 {
            let message = pending(round).0.release().1;
            let (held, mut freed) = pending(round);
            freed.extend(watched(|| drop(held)).2);
            let count = |b: &[u8], at: usize| b.windows(16).filter(|w| *w == &message[at..at + 16]).count();
            let ours = (0..message.len() / 32).map(|p| 32 * p);
            assert_eq!(ours.clone().find(|&at| count(&freed, at) > 0), None, "round {round}");
            let dropped = watched(|| drop(std::hint::black_box(message.clone()))).2;
            assert!(ours.clone().all(|at| count(&dropped, at) > 0));
        }
    });
}

#[test]
fn a_host_refuses_a_long_request_before_it_hashes() {
    let mut host = rime_earned::Host::new(&[1; 32], &[2; 32], common::world::LIMITS);
    host.admit(&LEAD).unwrap();
    let seen = [0, 1].map(|more| {
        let request = vec![6; common::world::LIMITS.bytes + more];
        let (result, largest, _) = watched(|| host.request(&LEAD, &[3; 48], 1, &request));
        (result.err(), largest >= request.len())
    });
    // The hash copies the request.
    assert_eq!(seen, [(Some(Abort::Refused), true), (Some(Abort::Malformed), false)]);
}
