//! Refusals after a failed call of ML-DSA-87, a failed draw of a nonce, an unsound image of a deal and a signature that
//! does not verify, each beside a twin that passes.
mod common;

use common::groups::Committee;
use common::steps::*;
use harness::seed::Seeds;
use rime_earned::groups::{self, Deal, Receiver, run};
use rime_earned::hooks::{fail_call, flatten};
use rime_earned::units::coordinator::set_message;
use rime_earned::{Abort, Answer, Parties, Row, fixed_set, pieces, plays};

const SEEDS: Seeds = Seeds::Fixed("outside");
const NAMELESS: Option<Abort> = Some(Abort::Nobody);
const FAULT: Option<Abort> = Some(Abort::Fault);

fn row(number: u8) -> Row {
    Row::find(number).unwrap()
}
/// The refusals of a call on new inputs while its first, second or later identity key or signature fails.
fn failing<S, T>(before: impl Fn() -> S, call: impl Fn(S) -> Result<T, Abort>) -> Vec<Option<Abort>> {
    let under = |n| {
        let input = before();
        fail_call(n);
        (call(input).err(), fail_call(u64::MAX))
    };
    let (twin, all) = under(u64::MAX);
    assert_eq!(twin, None);
    (0..all).map(|n| under(n).0).collect()
}

#[test]
fn a_failed_identity_key_is_not_enrolled() {
    assert_eq!(failing(|| (), |_| fixed_set::identity_key(&[1; 32])), [NAMELESS]);
    for form in [pieces::enrol, groups::enrol, groups::dealer_key] {
        assert_eq!(failing(|| (), |_| form(&[1; 64])), [NAMELESS]);
    }
}
#[test]
fn a_dealer_refuses_its_own_unsound_record() {
    let c = Committee::new(&row(205), SEEDS, 1);
    let asks = c.asks(7);
    for r in [0, 7, 8] {
        flatten(r);
        let made = Deal::new(&c.dealer, &c.description, &asks, &[1; 64]);
        flatten(usize::MAX);
        assert_eq!(made.err(), NAMELESS.filter(|_| r < 8), "{r}");
    }
}
#[test]
fn no_ask_and_no_parcel_leaves_after_a_failed_signature() {
    let c = Committee::new(&row(205), SEEDS, 1);
    assert_eq!(failing(|| (), |_| Receiver::start(&c.seeds[3], &c.description, &[7; 64])), [FAULT, NAMELESS]);
    let asks = c.asks(7);
    let deal = || Deal::new(&c.dealer, &c.description, &asks, &[1; 64]);
    assert_eq!(failing(|| (), |_| deal()), [FAULT]);
    for n in [0, 5, 9, 10] {
        let deal = deal().unwrap();
        let drawn = (0..10).map(|i| deal.drawn(i).unwrap()).collect();
        fail_call(n);
        assert_eq!(deal.finish(drawn).err(), NAMELESS.filter(|_| n < 10), "{n}");
        assert_eq!(fail_call(u64::MAX), 10);
    }
}
#[test]
fn a_run_on_groups_ends_at_a_failed_signature() {
    let (own, d) = common::runs::enrolled(&row(206), SEEDS);
    let start = |i: usize| run::KeyGen::start(&own[i], &d, 1, &SEEDS.get("run", i, 0));
    assert_eq!(failing(|| (), |_| start(0)), [FAULT]);
    let (mut all, mut sent): (Vec<_>, Vec<_>) = (0..10).map(|i| start(i).unwrap()).unzip();
    let mut relay = run::Relay::new(&d).unwrap();
    for _ in 1..4 {
        let replies = relay.round(&sent).unwrap();
        let next = |(k, r): (Box<run::KeyGen>, &Vec<u8>)| match k.reply(r) {
            Ok(run::Next::Round(k, out)) => (k, out),
            _ => panic!("a round"),
        };
        (all, sent) = all.into_iter().zip(&replies).map(next).unzip();
    }
    let replies = relay.round(&sent).unwrap();
    fail_call(4);
    let ends: Vec<_> = all.into_iter().zip(&replies).map(|(k, r)| k.reply(r).err()).collect();
    assert_eq!(fail_call(u64::MAX), 10);
    assert!((0..10).all(|i| ends[i] == NAMELESS.filter(|_| i == 4)), "{ends:?}");
}
#[test]
fn a_run_on_pieces_ends_at_a_failed_signature() {
    use common::pieces::{Holder, holders, start, step};
    let first = || holders(&row(204), SEEDS).unwrap().remove(0);
    assert_eq!(failing(first, |mut p| start(&mut p, &[7; 32])), [FAULT, NAMELESS]);
    // The first party before the reply to round r.
    let before = |r: usize| {
        let mut parties = holders(&row(204), SEEDS).unwrap();
        let mut sent: Vec<_> = parties.iter_mut().map(|p| start(p, &[7; 32]).unwrap()).collect();
        for _ in 1..r {
            let reply = sent.concat();
            sent = parties.iter_mut().map(|p: &mut Holder| step(p, &reply, 1).unwrap()).collect();
        }
        (parties.remove(0), sent.concat())
    };
    for r in 1..8 {
        let ends =
            |(mut p, b): (Holder, Vec<u8>)| step(&mut p, &b, 1).inspect_err(|_| assert!(p.run.is_none()));
        assert_eq!(failing(|| before(r), ends), [NAMELESS], "{r}");
    }
}
#[test]
fn a_run_of_a_fixed_set_ends_at_a_failed_signature() {
    use common::fixed::{holders, step};
    let first = || holders(&row(201), SEEDS).unwrap().remove(0);
    assert_eq!(failing(first, |mut p| p.start(&[7; 32])), [FAULT]);
    let before = |r: usize| {
        let mut parties = holders(&row(201), SEEDS).unwrap();
        let mut relay = fixed_set::Relay::new(&parties[0].description).unwrap();
        let mut sent: Vec<_> = parties.iter_mut().map(|p| p.start(&[7; 32]).unwrap()).collect();
        for _ in 1..r {
            let replies = relay.round(&sent).unwrap();
            sent = parties.iter_mut().zip(&replies).map(|(p, m)| step(p, m, 1).unwrap()).collect();
        }
        (parties.remove(0), relay.round(&sent).unwrap().remove(0))
    };
    let ends = |r| failing(|| before(r), |(mut p, b)| step(&mut p, &b, 1));
    assert_eq!([ends(1), ends(2), ends(3), ends(4)], [vec![NAMELESS], vec![], vec![], vec![NAMELESS]]);
}

#[test]
fn a_failed_draw_of_a_nonce_ends_commit() {
    for at in ALL {
        let d = &mut Desk::new(at, 61);
        let r = d.c.begin(d.set, &[1; 32]).unwrap().1;
        assert!(d.nodes[0].p.commit(&d.account, &[3; 48], &r[0]).is_ok());
        d.change_first(plays::fail_coarse);
        assert_eq!(d.nodes[0].p.commit(&d.account, &[3; 48], &r[0]).err(), NAMELESS);
    }
}

/// The answers to the first request of Respond in the same four sessions, under this context and message.
fn answers(at: (u8, Parties), ctx: &[u8], msg: &[u8]) -> Vec<Answer> {
    let d = &mut Desk::sized(at, 0, 60, (2, 1, 16));
    let answer = |_| {
        let (states, mut session, r) = wanted(d);
        let replies: Vec<_> = (0..).zip(states).map(|(l, s)| ok(respond_one(d, l, s, &r[l])).1).collect();
        set_message(&mut session, ctx, msg);
        session.responded(&d.c, &replies).unwrap().1
    };
    (0..4).map(answer).collect()
}
#[test]
fn the_coordinator_gives_no_signature_that_fails_verify() {
    for at in ALL {
        assert!(answers(at, b"", b"m").iter().any(|x| matches!(x, Answer::Signed(_))), "{at:?}");
        for (ctx, msg) in [(&b""[..], &b"n"[..]), (b"c", b"m")] {
            assert!(answers(at, ctx, msg).iter().all(|x| *x == Answer::Failed), "{at:?}");
        }
    }
}
/// No draw fails, or some fail among good ones.
#[test]
fn a_failed_draw_at_a_later_attempt_ends_commit() {
    for (at, by) in [(ALL[0], 4000), (ALL[1], 2850)] {
        let d = &mut Desk::new(at, 62);
        let r = d.c.begin(d.set, &[1; 32]).unwrap().1;
        let mut failed = |by| {
            d.change_first(|g| plays::lower_coarse(g, by));
            let ends = (1..9).filter_map(|n| d.nodes[0].p.commit(&LEAD, &[n; 48], &r[0]).err());
            ends.inspect(|why| assert_eq!(*why, Abort::Nobody)).count()
        };
        let some = failed(by);
        assert!(failed(0) == 0 && some > 0 && some < 8, "{at:?} {some}");
    }
}
