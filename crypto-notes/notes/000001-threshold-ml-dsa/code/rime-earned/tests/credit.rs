//! The credit: its start, rise, ceiling and charge, the account of a state, and waits.
mod common;

use common::steps::*;
use common::world::ids;
use harness::seed::Seeds;
use rime_earned::{Abort, Answer, Committed, Flagged, Opened, Refined, Revealed, Stop, plays};

#[test]
fn the_credit_starts_at_zero_and_rises_by_k_at_open_alone_up_to_the_ceiling() {
    for at in ALL {
        let d = &mut Desk::sized(at, 0, 1, (3, 2, 8));
        assert_eq!(d.credit(), 0);
        let (states, session, r) = commit(d);
        assert_eq!(d.credit(), 0);
        let (states, replies) = each(d, states, &r, open_one);
        assert_eq!(d.credit(), 3);
        let (session, r) = session.opened(&d.c, &replies).unwrap();
        let (states, replies) = each(d, states, &r, refine_one);
        let (session, r) = session.refined(&d.c, &replies).unwrap().reveal(&d.c, b"", b"m").unwrap();
        let (states, replies) = each(d, states, &r, reveal_one);
        let r = session.revealed(&d.c, &replies).unwrap().1;
        each(d, states, &r, sign_one);
        assert_eq!(d.credit(), 3);
        let seen: Vec<u64> = (0..3).map(|_| (open(d), d.credit()).1).collect();
        assert_eq!(seen, [6, 8, 8]);
        assert_eq!(d.nodes[0].p.credit(&d.gid(), &OTHER), 0);
        assert_eq!(d.nodes[0].p.credit(&d.gid(), &STRANGER), 0);
        assert_eq!(d.nodes[0].p.credit(&[0; 64], &LEAD), 0);
    }
}

#[test]
fn a_refused_open_raises_nothing() {
    for at in ALL {
        let d = &mut Desk::new(at, 2);
        let list = d.list();
        for place in [1, HEAD, list] {
            assert!(on(d, commit, at_open, |r| flipped(r, place)).is_err());
        }
        let (mut states, _, r) = commit(d);
        let r = spoiled(d, &r[0], list + 128 * d.t(), 2);
        assert!(at_open(d, states.remove(0), &r).is_err());
        assert!(on(d, commit, at_open, |r| r[..r.len() - 1].to_vec()).is_err());
        let (mut states, _, r) = commit(d);
        let x = &mut d.nodes[0];
        assert!(states.remove(0).open(&mut x.p, &LEAD, &x.file, d.set << 1 | 1, &r[0]).is_err());
        assert_eq!(d.credit(), 0);
        assert!(on(d, commit, at_open, |r| r.to_vec()).is_ok());
        assert_eq!(d.credit(), 3);
    }
}

#[test]
fn a_response_costs_d_and_a_short_credit_waits() {
    for at in ALL {
        let d = &mut Desk::sized(at, 0, 3, (3, 5, 20));
        let mut s = first_flagged(d);
        while d.credit() < 20 {
            open(d);
        }
        // Three responses cost 15, and a list of five, which (E1) reads before each other test, costs too much.
        let r = ask(&s, &[0, 1, 2, 3, 4]);
        let Err(Stop::Wait(same, reply)) = respond_one(d, 0, s, &r) else { panic!("a wait") };
        assert!(reply == wait(&r) && d.credit() == 20);
        s = same;
        for (j, left) in [(0, 15), (2, 10), (1, 5)] {
            let r = ask(&s, &[j]);
            s = ok(respond_one(d, 0, s, &r)).0;
            assert_eq!(d.credit(), left);
        }
    }
}

#[test]
fn a_credit_of_n_d_pays_for_n_responses_and_one_less_waits() {
    for (k, list, waits) in
        [(4, vec![0], true), (5, vec![0], false), (9, vec![0, 1], true), (10, vec![0, 1], false)]
    {
        let d = &mut Desk::sized(ALL[0], 0, 4, (2, 5, k));
        let s = first_flagged(d);
        while d.credit() < k {
            open(d);
        }
        let r = ask(&s, &list);
        assert_eq!(at_respond(d, s, &r).err(), waits.then(|| Why::Wait(wait(&r))));
        assert_eq!(d.credit(), if waits { k } else { 0 });
    }
}

#[test]
fn a_wait_leaves_the_state_and_comes_before_each_other_test() {
    for at in ALL {
        let d = &mut Desk::sized(at, 0, 5, (2, 16, 64));
        let mut s = first_flagged(d);
        assert!(d.credit() < 16);
        let r = ask(&s, &[1]);
        // A request that names another state, another step or no attempt below K waits as well.
        for bad in [r.clone(), flipped(&r, 1), with(&r, 0, &[5]), ask(&s, &[9]), [&r[..], &[0]].concat()] {
            let Err(Stop::Wait(same, reply)) = respond_one(d, 0, s, &bad) else { panic!("a wait") };
            assert!(reply.len() == ECHO && reply == wait(&bad));
            s = same;
        }
        while d.credit() < 16 {
            open(d);
        }
        let (s, reply) = ok(respond_one(d, 0, s, &r));
        assert!(reply.len() > ECHO && d.credit() < 2);
        // A list with no whole entry asks for nothing, so it meets the other tests, which end the state.
        let r = [&ask(&s, &[])[..], &[0]].concat();
        assert_eq!(at_respond(d, s, &r), Err(MALFORMED));
    }
}

#[test]
fn a_response_that_does_not_fit_is_paid_and_erased() {
    for at in [ALL[0], ALL[1]] {
        let d = &mut Desk::sized(at, 0, 6, (3, 1, 64));
        for wide in [false, true] {
            let mut s = first_flagged(d);
            if wide {
                plays::widen(&mut s, 1);
            }
            let (r, before) = (ask(&s, &[0, 1]), d.credit());
            let (s, reply) = ok(respond_one(d, 0, s, &r));
            assert!(reply[ECHO] == if wide { 1 } else { 3 } && d.credit() == before - 2);
            assert_eq!((reply.len() - ECHO - 1) % 608, 0);
            assert_eq!(
                (reply.len() - ECHO - 1) / 608,
                (2 - usize::from(wide)) * if at.0 == 201 { 5 } else { 7 }
            );
            let r = ask(&s, &[1]);
            assert_eq!(at_respond(d, s, &r), Err(REFUSED));
        }
    }
}

#[test]
fn expire_and_failed_checks_give_nothing_back() {
    let d = &mut Desk::sized(ALL[0], 0, 7, (2, 1, 1000));
    let mut opened = 0;
    let mut seen = |d: &Desk, spent: u64| {
        opened = 2 * d.sessions;
        assert_eq!(d.credit(), opened - spent);
    };
    assert!(open(d).0.remove(0).expire(&LEAD).is_none());
    seen(d, 0);
    assert!(refine(d).0.remove(0).expire(&LEAD).is_none());
    seen(d, 0);
    assert!(reveal(d).0.remove(0).expire(&LEAD).is_none());
    seen(d, 0);
    let s = first_flagged(d);
    let r = ask(&s, &[0]);
    assert!(ok(respond_one(d, 0, s, &r)).0.expire(&LEAD).is_none());
    seen(d, 1);
    assert!(on(d, open, at_refine, |r| flipped(r, HEAD)).is_err());
    assert!(on(d, refine, at_reveal, |r| flipped(r, r.len() - 1)).is_err());
    assert!(on(d, reveal, at_sign, |r| flipped(r, HEAD)).is_err());
    assert!(on(d, asked, at_respond, |r| flipped(r, HEAD)).is_err());
    seen(d, 1);
}

#[test]
fn e0_a_stranger_gets_nothing_and_the_state_stays() {
    fn stays<S, N>(
        d: &mut Desk,
        before: fn(&mut Desk) -> Step<S>,
        step: impl Fn(&mut Desk, usize, S, &[u8]) -> Next<N, S>,
        expire: fn(S, &[u8; 32]) -> Option<S>,
        account: fn(&S) -> &[u8; 32],
    ) {
        let (mut states, _, r) = before(d);
        let (mut s, credit) = (states.remove(0), d.credit());
        assert_eq!(account(&s), &LEAD);
        for caller in [OTHER, STRANGER] {
            d.account = caller;
            // It comes before the tests on the request.
            for request in [&r[0][..], &[], &flipped(&r[0], 1)] {
                let Err(Stop::Stranger(same)) = step(d, 0, s, request) else { panic!("a stranger") };
                s = same;
            }
            s = expire(s, &caller).expect("the state stays");
            assert_eq!(d.credit(), 0);
        }
        d.account = LEAD;
        assert_eq!(d.credit(), credit);
        assert!(step(d, 0, s, &r[0]).is_ok());
        assert!(expire(before(d).0.remove(0), &LEAD).is_none());
    }
    for at in ALL {
        let d = &mut Desk::sized(at, 0, 8, (2, 1, 16));
        stays(d, commit, open_one, Committed::expire, Committed::account);
        stays(d, open, refine_one, Opened::expire, Opened::account);
        stays(d, refine, reveal_one, Refined::expire, Refined::account);
        stays(d, reveal, sign_one, Revealed::expire, Revealed::account);
        stays(d, asked, respond_one, Flagged::expire, Flagged::account);
    }
}

#[test]
fn each_account_has_a_credit_of_its_own() {
    let d = &mut Desk::sized(ALL[0], 0, 9, (2, 8, 32));
    d.account = OTHER;
    let theirs = first_flagged(d);
    let had = d.credit();
    assert!(had < 8);
    d.account = LEAD;
    while d.credit() < 16 {
        open(d);
    }
    // The sessions of one account pay for no response of the other.
    d.account = OTHER;
    let r = ask(&theirs, &[0]);
    let Err(Stop::Wait(theirs, _)) = respond_one(d, 0, theirs, &r) else { panic!("a wait") };
    while d.credit() < 8 {
        open(d);
    }
    assert!(respond_one(d, 0, theirs, &r).is_ok() && d.credit() < 2);
    d.account = LEAD;
    assert_eq!(d.credit(), 16);
    // A second admission of an account changes nothing.
    d.nodes[0].p.admit(&LEAD);
    assert_eq!(d.credit(), 16);
}

#[test]
fn each_key_has_a_credit_and_a_rest_of_its_own() {
    let size = (2, 8, 32);
    let (a, b) = (&mut Desk::sized(ALL[0], 0, 10, size), &mut Desk::sized(ALL[0], 1, 10, size));
    let apart = (plays::rest(&open(a).0[0]), plays::rest(&open(b).0[0]));
    assert_ne!(apart.0, apart.1);
    // One process takes up both keys, and serves each desk in turn.
    a.restart(0);
    assert!(a.nodes[0].p.take_up(b.signer(0), DATE));
    let turn = |a: &mut Desk, b: &mut Desk| std::mem::swap(&mut a.nodes[0].p, &mut b.nodes[0].p);
    while a.credit() < 16 {
        assert_eq!(plays::rest(&open(a).0[0]), apart.0);
    }
    turn(a, b);
    assert_eq!(b.credit(), 0);
    let s = first_flagged(b);
    assert_eq!(plays::rest(&open(b).0[0]), apart.1);
    let (r, short) = (ask(&s, &[0, 1]), b.credit());
    assert!(short < 16);
    let Err(Stop::Wait(s, _)) = respond_one(b, 0, s, &r) else { panic!("a wait") };
    while b.credit() < 16 {
        open(b);
    }
    assert!(respond_one(b, 0, s, &r).is_ok() && b.credit() == 0);
    turn(a, b);
    assert_eq!(a.credit(), 16);
}

#[test]
fn a_second_recover_changes_nothing_and_a_new_process_starts_at_zero() {
    for at in ALL {
        let d = &mut Desk::new(at, 11);
        let (mut states, _, r) = open(d);
        let (own, next) = (ids(d.set)[0], ids(d.set)[1]);
        for i in [own, next] {
            let again = d.signer(i);
            assert!(!d.nodes[0].p.take_up(again, DATE + 1));
        }
        assert!(d.credit() == 3 && d.nodes[0].p.signer(&d.gid()).unwrap().party() == d.party(0));
        assert!(d.nodes[0].p.signer(&[0; 64]).is_none() && d.nodes[0].p.group(&[0; 64]).is_none());
        assert!(at_refine(d, states.remove(0), &r[0]).is_ok());
        d.restart(0);
        assert_eq!(d.credit(), 0);
    }
}

#[test]
fn the_coordinator_keeps_the_other_responses_and_asks_once_more() {
    for at in [ALL[0], ALL[3], ALL[4]] {
        let d = &mut Desk::sized(at, 0, 12, (2, 5, 20));
        assert_eq!(d.c.refill(), 3);
        let mut signed = 0;
        for (refill, late) in [(true, 1), (false, 1), (true, 0)] {
            // All but one signer have the credit.
            (0..3).for_each(|_| drop(open(d)));
            d.restart(late);
            let (states, session, r) = wanted(d);
            assert!(d.nodes[late].p.credit(&d.gid(), &LEAD) < 5);
            let (mut replies, mut waiting) = (Vec::new(), None);
            for (l, s) in states.into_iter().enumerate() {
                match respond_one(d, l, s, &r[l]) {
                    Err(Stop::Wait(s, reply)) => {
                        waiting = Some(s);
                        replies.push(reply);
                    }
                    other => replies.push(ok(other).1),
                }
            }
            assert!(session.answers(late, &replies[late]) && !session.answers(1 - late, &replies[late]));
            let (session, answer) = session.responded(&d.c, &replies).unwrap();
            assert_eq!(answer, Answer::Waiting(vec![late]));
            // A late copy of the first wait answers nothing from here on.
            assert!(!session.answers(late, &replies[late]));
            if refill {
                (0..d.c.refill()).for_each(|_| drop(open(d)));
            }
            let (session, again) = session.again(&d.c).unwrap();
            assert_eq!(again, [r[late].clone()]);
            assert!(!session.answers(late, &replies[late]));
            match respond_one(d, late, waiting.unwrap(), &again[0]) {
                Ok((_, reply)) => {
                    assert!(session.answers(late, &reply));
                    let (session, answer) = session.responded(&d.c, &[reply]).unwrap();
                    assert!(refill && !session.answers(late, &replies[late]));
                    if let Answer::Signed(sig) = answer {
                        harness::stock::assert_verifies(d.c.group().public_key(), b"", b"m", &sig);
                        signed += 1;
                    }
                }
                Err(Stop::Wait(_, reply)) => {
                    assert!(!refill);
                    assert_eq!(session.responded(&d.c, &[reply]).err(), Some(Abort::Waited));
                }
                Err(_) => panic!("no end"),
            }
        }
        assert!(signed > 0);
    }
}

#[test]
fn a_wait_has_one_form_and_names_nobody() {
    let d = &mut Desk::sized(ALL[0], 0, 13, (1, 1, 16));
    type Change = fn(&[Vec<u8>]) -> Vec<u8>;
    let cases: [(Change, Result<Answer, Abort>); 5] = [
        (|r| wait(&r[1]), Ok(Answer::Waiting(vec![1]))),
        (|r| wait(&r[0]), Err(Abort::Stale)),
        (|r| flipped(&wait(&r[1]), 15), Err(Abort::Stale)),
        (|r| [wait(&r[1]), vec![0]].concat(), Err(Abort::Stale)),
        (|r| wait(&r[1])[..15].to_vec(), Err(Abort::Stale)),
    ];
    for (change, want) in cases {
        let (states, session, r) = wanted(d);
        let mut replies = each(d, states, &r, respond_one).1;
        replies[1] = change(&r);
        assert_eq!(session.responded(&d.c, &replies).map(|x| x.1), want);
    }
    // Two of three wait. Their next replies are true, swapped, a second wait, too many, or ahead of again().
    for case in 0..5 {
        let (states, session, r) = wanted(d);
        let replies = each(d, states, &r, respond_one).1;
        let first = [wait(&r[0]), replies[1].clone(), wait(&r[2])];
        let (session, answer) = session.responded(&d.c, &first).unwrap();
        assert_eq!(answer, Answer::Waiting(vec![0, 2]));
        if case == 4 {
            assert_eq!(
                session.responded(&d.c, &[first[0].clone(), first[2].clone()]).err(),
                Some(Abort::Refused)
            );
            continue;
        }
        let (session, again) = session.again(&d.c).unwrap();
        assert_eq!(again, [r[0].clone(), r[2].clone()]);
        let (late, want) = match case {
            0 => (vec![replies[0].clone(), replies[2].clone()], None),
            1 => (vec![replies[2].clone(), replies[0].clone()], Some(Abort::Stale)),
            2 => (vec![replies[0].clone(), wait(&r[2])], Some(Abort::Waited)),
            _ => (replies.clone(), Some(Abort::Refused)),
        };
        assert_eq!(session.responded(&d.c, &late).err(), want);
    }
    // A false echo beside a wait is stale at once.
    let (states, session, r) = wanted(d);
    let replies = each(d, states, &r, respond_one).1;
    let first = [wait(&r[0]), flipped(&replies[1], 0), replies[2].clone()];
    assert_eq!(session.responded(&d.c, &first).err(), Some(Abort::Stale));
    // A wait answers no request of another step.
    let (_, session, r) = reveal(d);
    assert!(!session.answers(0, &wait(&r[0])));
}

/// A lying coordinator runs three processes of the first signer under two accounts, in an order that the seed fixes.
fn schedule(at: (u8, u64), seed: u64) -> (u64, u64) {
    let (k, price, ceiling) = (2, 4, 16);
    let d = &mut Desk::sized(at, 0, 100 + seed, (k, price, ceiling));
    let own = ids(d.set)[0];
    let mut idle = [(d.node(own), 1), (d.node(own), 2)];
    let (mut held, mut running): (Vec<(Flagged, u64)>, u64) = (Vec::new(), 0);
    let (mut opened, mut given, mut waits) = (0, 0, 0);
    for step in 3..70 {
        let coin: [u8; 4] = Seeds::Run(seed).get("schedule", 0, step);
        if coin[0] % 4 < 2 {
            let other = &mut idle[usize::from(coin[0] % 2)];
            std::mem::swap(&mut d.nodes[0], &mut other.0);
            std::mem::swap(&mut running, &mut other.1);
        }
        d.account = if coin[1] < 128 { LEAD } else { OTHER };
        let (before, sessions) = (d.credit(), d.sessions);
        match coin[2] % 16 {
            0 => {
                d.restart(0);
                running = step;
            }
            1 | 3 => drop(open(d)),
            2 => drop(on(d, commit, at_open, |r| flipped(r, HEAD))),
            4..8 => held.push((first_flagged(d), running)),
            _ if held.is_empty() => (),
            _ => {
                // Most requests go to a state of this process and account.
                let own = held.iter().position(|x| x.1 == running && x.0.account() == &d.account);
                let any = usize::from(coin[3]) % held.len();
                let (s, home) = held.remove(own.filter(|_| coin[3] & 3 > 0).unwrap_or(any));
                let list: &[u16] = [&[0][..], &[1], &[0, 1]][usize::from(coin[3] >> 4) % 3];
                let r = ask(&s, list);
                match respond_one(d, 0, s, &r) {
                    Ok((s, _)) => {
                        given += list.len() as u64;
                        assert_eq!(d.credit(), before - price * list.len() as u64);
                        held.push((s, home));
                    }
                    Err(Stop::Wait(s, _)) => {
                        waits += 1;
                        held.push((s, home));
                    }
                    Err(Stop::Stranger(s)) => held.push((s, home)),
                    Err(Stop::Ended(_)) => assert_eq!(d.credit(), before),
                }
            }
        }
        if coin[2] % 16 != 2 {
            opened += k as u64 * (d.sessions - sessions);
        }
        assert!(price * given <= opened && d.credit() <= ceiling);
    }
    (given, waits)
}
#[test]
fn responses_times_d_never_pass_attempts_over_processes_accounts_and_restarts() {
    let jobs: Vec<_> = (0..4).map(|x| std::thread::spawn(move || schedule(ALL[x as usize % 3], x))).collect();
    let runs: Vec<_> = jobs.into_iter().map(|job| job.join().unwrap()).collect();
    println!("responses and waits: {runs:?}");
    assert!(runs.iter().map(|x| x.0).sum::<u64>() >= 8 && runs.iter().map(|x| x.1).sum::<u64>() >= 4);
}
