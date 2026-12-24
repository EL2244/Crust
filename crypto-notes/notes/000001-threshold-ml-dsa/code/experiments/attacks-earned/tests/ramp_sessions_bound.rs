//! Bound sessions of Rime on a ramp at 7 of 10, outside the premise of one good signer on each list.
#![allow(clippy::result_large_err)]
extern crate self as rime_wider;
include!("common/ramp_source.rs");
#[path = "common/judge.rs"]
mod judge;
#[path = "common/ramp_sessions.rs"]
mod play;
#[allow(dead_code)]
#[path = "../../../rime-wider/examples/bound.rs"]
mod runs;

use attacks_earned::algebra::{from_responses, minus};
use attacks_earned::{report, source};
use mldsa::Poly;
use play::{
    BOUND, PLAIN, Ran, SET, Waiting, add, all_bound, at, honest, honest_bound, hunt, key_from, keys_in,
};
use play::{lying_bound, name, ones, responses, share, signs, spread, told};
use runs::demo::{self, ran};
use std::collections::HashMap;

const MESSAGE: &[u8] = b"the one approved message";

fn bytes(step: &str, i: Party, draw: u64) -> [u8; 48] {
    source(step, i.into(), draw)
}

/// A process of party i after Offer. A second call with the same numbers is a copy, or a source that repeats.
fn offered(i: Party, session: u64, draw: u64) -> (bound::Offered, Vec<u8>) {
    let ask = bound::Session::ask(&BOUND.0, &name("bound/name", session));
    at(&BOUND.1, i).on_offer(&ask, &bytes("bound/offer", i, draw)).unwrap()
}

/// The request of Commit for parties 1 to 7, in which party i offers on draw(i). The states are formed where they serve.
fn list(session: u64, draw: impl Fn(Party) -> u64) -> Vec<u8> {
    let offers: Vec<_> = (1..=7).map(|i| offered(i, session, draw(i)).1).collect();
    bound::Session::offered(&BOUND.0, SET, &name("bound/name", session), &offers).unwrap().1
}

/// The same process after Commit on a list.
fn committed(i: Party, session: u64, draw: u64, list: &[u8], later: u64) -> Waiting<bound::Committed> {
    let p = at(&BOUND.1, i);
    (i, ran(p.on_commit(offered(i, session, draw).0, list, &bytes("bound/commit", i, later))).unwrap())
}

fn stores(parties: &[Party]) -> Vec<&'static Signer> {
    parties.iter().map(|&i| &at(&BOUND.1, i).0).collect()
}

/// The pairs among twenty sessions of an honest coordinator, each on a new message, whose signatures give the key.
fn public(
    session: impl Fn(u64) -> u64 + Sync,
    offer: impl Fn(Party, u64) -> u64 + Sync,
    commit: impl Fn(u64) -> u64 + Sync,
) -> String {
    let run = |n: u64| {
        let (first, later) =
            (|i| bytes("bound/offer", i, offer(i, n)), |i| bytes("bound/commit", i, commit(n)));
        honest_bound(SET, &name("bound/name", session(n)), first, later, &n.to_le_bytes())
    };
    format!("{} of 190 pairs of sessions give the key", keys_in(&BOUND.0.0, &spread(20, run)))
}

/// Signers and coordinator come back from images that were taken between two sessions, and all sources give new bytes.
/// In the bound form each image holds the offer for the next session, and in the plain form it holds no state.
#[test]
fn a_restore_with_offers_in_hand() {
    report(
        format!("bound, all restored: {}", public(|_| 1, |_, _| 1, |n| n)),
        "bound, all restored: 0 of 190 pairs of sessions give the key",
    );
    let anew = |i, n| if i == 7 { 100 + n } else { 1 };
    report(
        format!("bound, six restored and one offers anew: {}", public(|_| 1, anew, |n| n)),
        "bound, six restored and one offers anew: 0 of 190 pairs of sessions give the key",
    );
    let plain =
        |n: u64| honest(&PLAIN, SET, &name("bound/name", 1), |i| bytes("plain", i, n), &n.to_le_bytes());
    report(
        format!("plain, all restored: {} of 190 pairs give the key", keys_in(&PLAIN.0, &spread(20, plain))),
        "plain, all restored: 0 of 190 pairs give the key",
    );
}

/// All sources repeat, at Offer and at Commit.
#[test]
fn a_repeated_name_beside_repeated_bytes() {
    report(
        format!("one name: {}", public(|_| 2, |_, _| 2, |_| 2)),
        "one name: 7 of 190 pairs of sessions give the key",
    );
    report(
        format!("new names: {}", public(|n| 200 + n, |_, _| 2, |_| 2)),
        "new names: 0 of 190 pairs of sessions give the key",
    );
}

/// Sessions on one list of parties 1 to 7 and one approved message, with a changed sum. In session n a copy of each
/// party in copied commits on its draw number later(n). A good party binds and answers a first session, and no other.
/// If it falls, the adversary reads its store after that session. A state follows from key, requests and bytes. So a
/// copy after Commit, a copy after Offer whose bytes of Commit repeat, and an image of any time that makes its offer
/// on this list and is run again on the same bytes are one program here.
fn on_one_list(
    corrupt: &[Party],
    copied: &[Party],
    good: Option<(Party, bool)>,
    later: fn(u64) -> u64,
) -> String {
    let run = |r: u64| {
        let (id, mut shown, mut corrupt) = (1000 * (r + 1), HashMap::new(), stores(corrupt));
        let list = list(id, |_| id);
        let copies =
            |n: u64| copied.iter().map(|&i| committed(i, id, id, &list, id + later(n))).collect::<Vec<_>>();
        if let Some((i, falls)) = good {
            let states = copies(0).into_iter().chain([committed(i, id, id, &list, id)]).collect();
            let first = lying_bound(&corrupt, &list, states, MESSAGE, 0, &mut shown).unwrap();
            if let Some(&k) = ones(first.flagged).first() {
                first.release(&all_bound(), &corrupt, &[k]);
            }
            corrupt.extend(stores(&[i]).into_iter().filter(|_| falls));
        }
        let open = |n: u64| lying_bound(&corrupt, &list, copies(n), MESSAGE, n, &mut shown);
        let gain = |x| signs(&BOUND.0.0, &key_from(&BOUND.0.0, &corrupt, SET, x));
        hunt(&all_bound(), &corrupt, 12, open, gain)
    };
    told(&spread(20, run), "a forgery")
}

#[test]
fn a_list_with_no_good_signer_gives_the_key() {
    let play = |what: &str, end: String| format!("{what}: {end}");
    report(
        play("7 copied, the same bytes at Commit", on_one_list(&[], &[1, 2, 3, 4, 5, 6, 7], None, |_| 0)),
        "7 copied, the same bytes at Commit: a forgery in 20 runs of 20, after 4.2 +- 0.4 sessions",
    );
    report(
        play(
            "3 corrupt, 4 copied, the same bytes at Commit",
            on_one_list(&[1, 2, 3], &[4, 5, 6, 7], None, |_| 0),
        ),
        "3 corrupt, 4 copied, the same bytes at Commit: a forgery in 20 runs of 20, after 2.5 +- 0.2 sessions",
    );
    report(
        play("3 corrupt, 3 copied, 1 good", on_one_list(&[1, 2, 3], &[4, 5, 6], Some((7, false)), |_| 0)),
        "3 corrupt, 3 copied, 1 good: 240 of 240 sessions end in a refusal, the first with Nobody",
    );
    let offers = on_one_list(&[1, 2, 3], &[4, 5, 6, 7], None, |n| n);
    report(
        play("3 corrupt, 4 copied after Offer, new bytes at Commit", offers),
        "3 corrupt, 4 copied after Offer, new bytes at Commit: a forgery in no run of 20, with 103 quotients from 240 sessions",
    );
}

#[test]
fn a_later_fall_of_the_good_signer_gives_the_key() {
    let play = |falls| on_one_list(&[1, 2], &[4, 5, 6, 7], Some((3, falls)), |_| 0);
    report(
        format!("2 corrupt, 4 copied, the good one falls later: {}", play(true)),
        "2 corrupt, 4 copied, the good one falls later: a forgery in 20 runs of 20, after 2.5 +- 0.2 sessions",
    );
    report(
        format!("the good one stands: {}", play(false)),
        "the good one stands: 240 of 240 sessions end in a refusal, the first with Nobody",
    );
}

/// Three signers are corrupt. All commit on a list at time 0, a backup of each honest signer is taken at 1 to 4, a session
/// runs at 5, the four are restored at 100, 103, 106 and 109, and a second session runs at 110. A host drops a state
/// that is older than 15 by its clock, and a clock inside the image goes back to the time of the backup. Hosts and
/// clocks are a model in this test.
#[test]
fn restores_at_different_times_add_up_on_a_list_that_waits() {
    let (corrupt, g) = (stores(&[1, 2, 3]), &BOUND.0.0);
    let play = |outside: &[Party]| {
        let run = |r: u64| {
            let (id, mut shown) = (50_000 + r, HashMap::new());
            let list = list(id, |_| id);
            let state = |i: Party| committed(i, id, id, &list, id);
            let first =
                lying_bound(&corrupt, &list, (4..=7).map(state).collect(), MESSAGE, 1, &mut shown).unwrap();
            let wanted: Vec<usize> = ones(first.flagged).into_iter().take(2).collect();
            let c: Vec<Poly> = wanted.iter().map(|&k| first.c(k)).collect();
            let z =
                if wanted.is_empty() { Vec::new() } else { first.release(&all_bound(), &corrupt, &wanted) };
            let clock =
                |i: Party| if outside.contains(&i) { 110 } else { (i - 3) + 110 - (100 + 3 * (i - 4)) };
            let held = |&i: &Party| clock(i) <= 15;
            let states: Vec<_> = (4..=7).filter(held).map(state).collect();
            let (back, second) = (states.len(), lying_bound(&corrupt, &list, states, MESSAGE, 2, &mut shown));
            let refused = second.as_ref().err().copied();
            let gives = || {
                let second = second.ok()?;
                let m = wanted.iter().position(|&k| second.flagged >> k & 1 == 1)?;
                let d = second.c(wanted[m]);
                let y = second.release(&all_bound(), &corrupt, &wanted[m..=m]);
                signs(g, &key_from(g, &corrupt, SET, from_responses(&z[m], &c[m], &y[0], &d)?)).then_some(())
            };
            (back, gives().is_some(), refused)
        };
        let runs = spread(40, run);
        format!(
            "{} of 4 states come back, refusal {:?}, a forgery on {} lists of 40",
            runs[0].0,
            runs[0].2,
            runs.iter().filter(|x| x.1).count()
        )
    };
    report(
        format!("clocks inside the images: {}", play(&[])),
        "clocks inside the images: 4 of 4 states come back, refusal None, a forgery on 21 lists of 40",
    );
    report(
        format!("one clock outside: {}", play(&[7])),
        "one clock outside: 3 of 4 states come back, refusal Some(Nobody), a forgery on 0 lists of 40",
    );
}

/// Sessions of an honest coordinator in which it asks for two attempts.
fn two_asked(purpose: u64, count: usize) -> Vec<(u64, Ran)> {
    let run = |n: u64| {
        let id = purpose + n;
        let (first, later) = (|i| bytes("bound/offer", i, id), |i| bytes("bound/commit", i, id));
        (id, honest_bound(SET, &name("bound/name", id), first, later, MESSAGE))
    };
    spread(32, run).into_iter().filter(|x| x.1.asked().len() == 2).take(count).collect()
}

/// A copy of party i after Flag, on the recorded requests.
fn again(i: Party, id: u64, x: &Ran) -> Flagged {
    let (p, c) = (at(&BOUND.1, i), committed(i, id, id, &x.requests[0], id).1.0);
    let r = ran(p.on_reveal(c, &x.requests[1], b"", MESSAGE)).unwrap().0;
    ran(p.on_flag(r, at(&x.flags, i))).unwrap().0
}

/// The reply of a copy of party 4 reaches the coordinator in place of the reply of the original.
#[test]
fn a_copy_that_is_given_another_request_gets_its_party_named() {
    let (g, sessions) = (&BOUND.0, two_asked(60_000, 3));
    let play = |cut: usize| {
        let end = |(id, x): &(u64, Ran)| {
            let mut desk = bound::Session::offered(g, SET, &name("bound/name", *id), &x.offers).unwrap().0;
            desk.committed(g, &x.replies[0]).unwrap();
            desk.reveal(g, b"", MESSAGE).unwrap();
            desk.revealed(g, &x.replies[1]).unwrap();
            let request = desk.flagged(g, &x.replies[2]).unwrap().unwrap();
            let mut values = x.replies[3].clone();
            values[3] =
                ran(BOUND.1[3].on_respond(again(4, *id, x), &request[..request.len() - cut])).unwrap();
            desk.responded(g, &values).err()
        };
        format!("{:?}", sessions.iter().map(end).collect::<Vec<_>>())
    };
    report(
        format!("the request cut to one attempt: refusals {}", play(2)),
        "the request cut to one attempt: refusals [Some(Party(4)), Some(Party(4)), Some(Party(4))]",
    );
    report(
        format!("the request of the original: refusals {}", play(0)),
        "the request of the original: refusals [None, None, None]",
    );
}

/// Three signers are corrupt. On each of four lists one honest signer is copied, and three are good. All answer two
/// attempts, and the copy is then asked for the first one alone. The adversary divides the difference of the two
/// responses by the last term of the challenge.
#[test]
fn a_copy_on_another_build() {
    let (g, mut sum, mut read) = (&BOUND.0.0, vec![[0; 256]; 5], 0);
    for (i, (id, x)) in (4..=7).zip(two_asked(70_000, 4)) {
        let k = x.asked()[0];
        let c = x.picks(g, MESSAGE)[k].as_ref().unwrap().c;
        let mut short = c;
        *short.iter_mut().rfind(|v| **v != 0).unwrap() = 0;
        let first = pack::take(&at(&x.replies[3], i)[LONG_HEAD..], 23, 5);
        let second = &responses(&at(&BOUND.1, i).0, again(i, id, &x), &[k])[0];
        let found = from_responses(&first, &c, second, &short).unwrap();
        read += usize::from(found == share(&at(&BOUND.1, i).0, SET));
        add(&mut sum, &found);
        assert!(minus(&c, &short).iter().filter(|v| **v != 0).count() == 1);
    }
    let forged = signs(g, &key_from(g, &stores(&[1, 2, 3]), SET, sum));
    report(
        format!("{read} of 4 shares read, {}", if forged { "a forgery" } else { "no forgery" }),
        "0 of 4 shares read, no forgery",
    );
}
