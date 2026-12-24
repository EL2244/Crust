//! What one party or the network can cost an honest coordinator (proofs/stateless-four.md, sections 5 and 8, and
//! section 11 of the specification). Coordinator and honest parties are those of the crate. The caller's timer is a
//! refusal (Link) that the play hands in for a silent party, and its clock is a count of the play.
mod signing;
use attacks_stateless::cheater::{Cheater, forges_by_six};
use attacks_stateless::session::{E, Seat, roundings};
use attacks_stateless::{report, roomy};
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::{Coordinator, Status};
use nunatak_stateless::link::{
    Fact, Given, Kind, Proof, Reply, Reported, Request, Stop, cookie, decrypt, encrypt, formatted, slot_hash,
    slot_place,
};
use signing::common::{Approves, ENDS_NONCE, FAILS, SIGNS, coordinator, four_triples};
use signing::{Answer, Game, J, drive, silent};

/// As E1, the cheater serves truly on its links, reports one true fact a session, and gives the signature once it has
/// no new fact. It takes failed attempts first, then roundings, then failed nonces, each from the top, so that no fact
/// goes unused.
fn drip() -> impl FnMut(usize, &[u8], Answer) -> Answer {
    let (mut first, mut found, mut told) = (false, Vec::<Reported>::new(), Vec::<Fact>::new());
    move |p, request, answer| {
        if let (J, Ok(Request::Start(s, _))) = (p, Request::decode(request)) {
            (first, found) = (s.roles[1] == J, Vec::new());
        }
        if p != J || !first {
            return answer;
        }
        let mut reply = Reply::decode(&answer?)?;
        found.append(&mut reply.report);
        let order = |r: &&Reported| match r.fact {
            Fact::Low(nu, a) => (2, nu, a),
            Fact::Rounding(nu, _) => (1, nu, 0),
            Fact::High(nu) => (0, nu, 0),
        };
        if let Some(one) = found.iter().filter(|r| reply.done && !told.contains(&r.fact)).max_by_key(order) {
            told.push(one.fact.clone());
            (reply.report, reply.signature) = (vec![one.clone()], None);
        }
        Ok(reply.encode())
    }
}

/// Four nonces and twelve attempts each, on six messages.
#[test]
#[ignore = "runs by its variant"]
fn one_fact_a_session() {
    let play = |i: usize| {
        roomy(|| {
            let mut game = Game::new();
            game.turn(i);
            let new = || coordinator(&game.w.pk, game.w.kd, &game.m, 1, 4, 0, 12, four_triples()).unwrap();
            let (mut calm, mut slow) = (new(), new());
            let sig = drive(&mut game.w.parties, &mut calm, &game.m, |_, _, answer| answer);
            assert!(sig.is_some() && sig == drive(&mut game.w.parties, &mut slow, &game.m, drip()));
            (calm.counts().sessions, slow.counts().sessions, slow.counts().failed_triples)
        })
    };
    let all = std::thread::scope(|s| {
        [0, 1, 2, 3, 4, 5].map(|i| s.spawn(move || play(i))).map(|t| t.join().unwrap())
    });
    let outcome = format!(
        "sessions {:?} become {:?}, failed triples {:?}",
        all.map(|x| x.0),
        all.map(|x| x.1),
        all.map(|x| x.2)
    );
    let as_built = "sessions [2, 2, 2, 2, 2, 2] become [3, 3, 3, 3, 3, 3], failed triples [1, 1, 1, 1, 1, 1]";
    report("one fact a session", &outcome, as_built);
}

/// The cheater serves truly until its last reply in the session that lists the attempt that signs, and refuses there.
/// It learns this attempt as E1 of the first triple. It gives no directed MAC, so that each triple finds its facts
/// anew. The honest triple comes last.
#[test]
fn true_service_until_the_last_step() {
    roomy(|| {
        let mut game = Game::with(&[(0, 0, FAILS), (0, 1, FAILS), (0, 2, ENDS_NONCE), (1, 0, SIGNS)]);
        let order = vec![[0, J, 2], [3, 0, J], [J, 2, 3], [2, 3, 0]];
        let (mut listed, mut signs) = (Vec::new(), None);
        let mut late = |p: usize, request: &[u8], answer: Answer| {
            if let (J, Ok(Request::Start(s, _))) = (p, Request::decode(request)) {
                listed = if s.kind == Kind::Attempts { s.items } else { Vec::new() };
            }
            let mut reply = Reply::decode(&answer?)?;
            if p == J {
                reply.report.iter_mut().for_each(|r| r.directed = [[0; 32]; 4]);
                listed.retain(|&(nu, a)| !reply.report.iter().any(|r| r.fact == Fact::Low(nu, a)));
                signs = signs.or(reply.signature.as_ref().map(|_| listed[0]));
                if reply.done && signs.is_some_and(|at| listed.contains(&at)) {
                    return Err(Abort::Order);
                }
            }
            Ok(reply.encode())
        };
        type Change<'a> = &'a mut dyn FnMut(usize, &[u8], Answer) -> Answer;
        let moves: [(&str, Change, &str); 3] = [
            ("four honest parties", &mut silent(4), "signed true, sessions 5, failed triples 0"),
            ("a silent party", &mut silent(J), "signed true, sessions 8, failed triples 3"),
            ("true service until the last step", &mut late, "signed true, sessions 16, failed triples 3"),
        ];
        for (name, change, as_built) in moves {
            let mut c = coordinator(&game.w.pk, game.w.kd, &game.m, 1, 1, 0, 2, order.clone()).unwrap();
            let signed = drive(&mut game.w.parties, &mut c, &game.m, change).is_some();
            let n = c.counts();
            let outcome =
                format!("signed {signed}, sessions {}, failed triples {}", n.sessions, n.failed_triples);
            report(name, &outcome, as_built);
        }
    })
}

/// The timer of the caller, in ticks. An honest answer takes one tick.
const TIMER: usize = 100;

/// A signing on a clock. The cheater answers one tick before the timer runs out. It can answer each Next with Cache,
/// and it can send reports of new draws of party x, numbered from 1, in place of its first answers.
fn on_a_clock(game: &mut Game, late: bool, replays: bool, (x, reports): (usize, u8)) -> String {
    let mut c = coordinator(&game.w.pk, game.w.kd, &game.m, 1, 1, 0, 2, four_triples()).unwrap();
    let (mut ticks, mut sent) = (0, 0);
    while *c.status() == Status::Going {
        let requests = c.requests();
        ticks += if late && requests.iter().any(|r| r.0 == J) { TIMER - 1 } else { 1 };
        for (p, request) in requests {
            if p == J && sent < reports {
                sent += 1;
                c.rekeyed(J, &core::array::from_fn(|y| if y == x { sent } else { 0 }));
                // If the report has not closed the request, its timer runs out.
                ticks += usize::from(c.take(J, &request, Err(Abort::Link)));
            } else if p == J && replays && matches!(Request::decode(&request), Ok(Request::Next(..))) {
                c.take(J, &request, Err(Abort::Cache));
            } else {
                c.take(p, &request, game.w.parties[p].answer_on(&request, &game.m));
            }
        }
    }
    format!("ticks {ticks}, rounds {}, failed triples {}", c.counts().rounds, c.counts().failed_triples)
}

#[test]
fn moves_that_fail_no_triple() {
    roomy(|| {
        let mut game = Game::with(&[(0, 0, SIGNS)]);
        for (name, late, replays, reports, as_built) in [
            ("calm", false, false, (3, 0), "ticks 19, rounds 19, failed triples 0"),
            ("late answers", true, false, (3, 0), "ticks 1881, rounds 19, failed triples 0"),
            ("and a replay in each round", true, true, (3, 0), "ticks 3564, rounds 19, failed triples 0"),
            (
                "and three reports on the fourth party",
                true,
                true,
                (3, 3),
                "ticks 3861, rounds 19, failed triples 0",
            ),
            ("a fourth report", true, true, (3, 4), "ticks 3764, rounds 19, failed triples 1"),
            ("a report on a member", true, true, (0, 1), "ticks 3466, rounds 19, failed triples 1"),
        ] {
            report(name, &on_a_clock(&mut game, late, replays, reports), as_built);
        }
    })
}

/// The cheater is silent, and party 0 approves late. Before that, requests under the bytes early reach party 0 in five
/// passes, from a copy of the coordinator that the adversary runs on leaked bytes, or from an earlier run on the same
/// bytes. The network keeps the refusals, and hands them in ahead of each later answer.
fn kept_refusals(game: &mut Game, early: u8) -> String {
    let new = |fresh: u8| {
        Coordinator::new(&game.w.pk, game.w.kd, b"", b"message", &[fresh; 32], 1, 1, 0, 2, four_triples())
            .unwrap()
    };
    let (mut ahead, mut c, mut kept) = (new(early).with_passes(5), new(1), Vec::<Stop>::new());
    let other = formatted(b"", b"another message").unwrap();
    while *ahead.status() == Status::Going {
        let requests = ahead.requests();
        let (p, request) = requests.iter().find(|r| r.0 == J).or(requests.iter().find(|r| r.0 == 0)).unwrap();
        if *p == 0 {
            kept.extend(game.w.parties[0].named_on(request, &other).err());
        }
        ahead.take(*p, request, Err(Abort::Link));
    }
    while *c.status() == Status::Going {
        let requests = c.requests();
        kept.iter().for_each(|stop| _ = c.take_named(0, Err(*stop)));
        for (p, request) in requests {
            let answer = game.w.parties[p].answer_on(&request, &game.m);
            c.take(p, &request, silent(J)(p, &request, answer));
        }
    }
    let taken = c.refusals().iter().filter(|r| **r == (0, Abort::Unapproved)).count();
    format!("kept {}, failures of the honest triple {taken}, signed {}", kept.len(), c.signer().is_some())
}

#[test]
fn fresh_bytes_that_leak_or_repeat() {
    roomy(|| {
        let mut game = Game::new();
        for (name, early, as_built) in [
            ("the same bytes for stamps", 1, "kept 5, failures of the honest triple 5, signed true"),
            ("other bytes", 2, "kept 5, failures of the honest triple 0, signed true"),
        ] {
            report(name, &kept_refusals(&mut game, early), as_built);
        }
    })
}

/// One request to E2 with 4,096 given facts, of which 4,095 carry false cookies.
#[test]
fn false_facts_in_one_request() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS)]);
        let (roles, one, mu) = ([0, J, 2], [(0, 0)], game.mu());
        let facts = game.round(&mut game.party(2), roles, 1, None).1;
        let (seen, first) = game.attempt(&mut game.party(2), roles, &one, &facts, None);
        let mut g = roundings(&facts).remove(0).1;
        g[0] ^= 1;
        let fact = Fact::Rounding(0, g);
        let guess =
            |i: u64| Given { fact: fact.clone(), proof: Proof::Cookie(harness::seed::fixed("guess", i)) };
        // The true fact comes last, and the last delivery holds false halves of the masks under the old MAC.
        let mut given: Vec<Given> = (0..4095).map(guess).chain(facts.clone()).collect();
        let mut deliveries = seen.deliveries[2][..=E + 3].to_vec();
        let (v, last) = (&seen.views[E + 3], &mut deliveries[E + 3]);
        let mut halves = decrypt(&game.j.pair[2], v, J, 2, last.inbox[1].as_ref().unwrap()).unwrap();
        halves[0] ^= 1;
        let sent = encrypt(&game.j.pair[2], v, J, 2, &halves);
        last.slots[slot_place(1, 2)] = Some(slot_hash(&game.w.kd, &sent));
        last.inbox[1] = Some(sent);
        let s = attacks_stateless::session::session(Kind::Attempts, roles, &game.m, &one);
        let request = Request::Replay(s, given.clone(), deliveries);
        let answer = Seat::answer(&mut game.party(2), &request, &game.m, &Default::default());
        report(
            "false cookies, then a false MAC on masks",
            &format!("{:?}", answer.err().flatten()),
            "Some(Fact)",
        );
        // Luck, which has chance 2^-256: the play makes one guess the cookie of party 2 on the false rounding.
        given[4095] = guess(4095);
        given[2000].proof = Proof::Cookie(cookie(&game.party(2).keys().cookie, &game.w.kd, &mu, &fact));
        for (name, given, as_built) in [
            ("a right guess among 4,096", &given[..], "E2 refuses reply 0 (Fact), forgery false"),
            ("a right guess alone", &given[2000..2001], "no refusal, forgery true"),
        ] {
            let mut again = Cheater::new(&game.j, &roundings(given));
            let seen =
                game.beside(&mut again, &mut game.party(2), roles, (Kind::Attempts, &one), given, None);
            let won = again.step_six(0).is_some_and(|two| {
                let one = first.step_six(0).expect("step 6").0;
                forges_by_six(&game.j, (&first.items[0].c, &one), (&again.items[0].c, &two.0))
            });
            report(name, &format!("{}, forgery {won}", seen.end()), as_built);
        }
    })
}

/// On links that are not authentic the network changes the cookies in the reports of honest parties. In the last two
/// plays party 3 is silent, so that only parties 0, 1 and 2 can sign.
#[test]
fn false_reports_in_an_honest_name() {
    roomy(|| {
        let mut game = Game::with(&[(0, 0, SIGNS)]);
        for (name, mut left, quiet, as_built) in [
            ("authentic links", [0; 4], 4, "failed triples 0, signed true"),
            ("one false report for E1", [0, 1, 0, 0], 4, "failed triples 1, signed true"),
            ("one for each evaluator", [0, 1, 1, 0], 4, "failed triples 2, signed true"),
            ("authentic links, a silent party", [0; 4], 3, "failed triples 0, signed true"),
            ("each report of E1 false, a silent party", [0, 99, 0, 0], 3, "failed triples 16, signed false"),
        ] {
            let order = vec![[0, 1, 2], [1, 2, 3], [2, 3, 0], [3, 0, 1]];
            let c = coordinator(&game.w.pk, game.w.kd, &game.m, 1, 1, 0, 2, order);
            let mut c = c.unwrap().with_passes(4);
            let sig = drive(&mut game.w.parties, &mut c, &game.m, |p, request, answer| {
                let mut reply = Reply::decode(&silent(quiet)(p, request, answer)?)?;
                if left[p] > 0 && !reply.report.is_empty() {
                    (left[p], reply.report[0].cookie) = (left[p] - 1, [1; 32]);
                }
                Ok(reply.encode())
            });
            let failed = c.counts().failed_triples;
            report(name, &format!("failed triples {failed}, signed {}", sig.is_some()), as_built);
        }
    })
}
