//! Plain sessions of Rime on a ramp at 7 of 10, and of group estimates at 3 of 10, under copies and repeated bytes.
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

use attacks_earned::{report, source};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::Poly;
use play::{
    Hunt, PLAIN, SET, Waiting, add, all, at, bare, combine, honest, hunt, key_from, keys_in, lying, name,
};
use play::{ones, responses, share, signs, spread, told, turned};
use runs::demo::{self, ran};

const MESSAGE: &[u8] = b"the one approved message";

/// A process of party i after Commit, under the name and on the bytes that the numbers fix. A second call with the same
/// numbers is a copy, or a source that repeats.
fn committed(key: &(Group, Vec<Signer>), i: Party, session: u64, draw: u64) -> Waiting<Committed> {
    let ask = Session::ask(&key.0, &name("copies/name", session));
    (i, at(&key.1, i).on_commit(&ask, &source("copies/bytes", i.into(), draw)).unwrap())
}

/// Nobody is corrupt and the coordinator is honest. In each of six runs of twelve sessions, on new names and messages,
/// the first signers repeat their bytes.
#[test]
fn two_public_signatures_give_the_key() {
    let play = |repeating: Party| {
        let run = |r: u64| {
            let session = |n: u64| {
                let draw = |i: Party| 100 * r + if i <= repeating { 0 } else { n + 1 };
                let bytes = |i: Party| source("public/bytes", i.into(), draw(i));
                honest(&PLAIN, SET, &name("public/name", 100 * r + n), bytes, &n.to_le_bytes())
            };
            let all: Vec<_> = (0..12).map(session).collect();
            let shared =
                |(n, a): (usize, &play::Ran)| all[..n].iter().filter(|b| a.flagged & b.flagged != 0).count();
            (all.iter().enumerate().map(shared).sum::<usize>(), keys_in(&PLAIN.0, &all))
        };
        let runs = spread(6, run);
        let (flagged, keys): (usize, usize) =
            (runs.iter().map(|x| x.0).sum(), runs.iter().map(|x| x.1).sum());
        format!(
            "{repeating} of 7 repeat: of 396 pairs of sessions {flagged} pass one attempt twice, {keys} give the key"
        )
    };
    report(play(7), "7 of 7 repeat: of 396 pairs of sessions 68 pass one attempt twice, 31 give the key");
    report(play(6), "6 of 7 repeat: of 396 pairs of sessions 70 pass one attempt twice, 0 give the key");
}

/// Nobody is corrupt. The first signers repeat their bytes, all approve one message, and the coordinator changes the
/// sum in each session.
#[test]
fn one_message_and_a_changed_sum_give_the_key() {
    let play = |repeating: Party, runs: u64, cap: u64| {
        let run = |r: u64| {
            let open = |n: u64| {
                let draw = |i: Party| 1000 * r + if i <= repeating { 0 } else { n };
                let states = (1..=7).map(|i| committed(&PLAIN, i, 1000 * r + n, draw(i))).collect();
                lying(&PLAIN, SET, states, MESSAGE, n, &turned(&PLAIN.0, n))
            };
            let gain = |x| signs(&PLAIN.0, &key_from(&PLAIN.0, &[], SET, x));
            hunt(&all(&PLAIN.1), &[], cap, open, gain)
        };
        format!("{repeating} of 7 repeat: {}", told(&spread(runs, run), "a forgery"))
    };
    report(play(7, 60, 40), "7 of 7 repeat: a forgery in 60 runs of 60, after 4.7 +- 0.3 sessions");
    report(play(6, 20, 12), "6 of 7 repeat: a forgery in no run of 20, with 61 quotients from 240 sessions");
}

/// Each party in copied is copied after Commit in a session of its own, with a set, a name and a message of its own,
/// which runs to its end beside good signers. Later the copies join sessions of parties 1 to 7 on one approved message.
/// Parties below first are corrupt, those in good take part with new bytes, and nobody runs at the other places. size
/// holds the number of runs and the most sessions in a run.
fn joined(
    first: Party,
    copied: &[Party],
    good: &[Party],
    size: [u64; 2],
    gain: impl Fn(Vec<Poly>) -> bool + Sync,
) -> Vec<Hunt> {
    let corrupt: Vec<&Signer> = PLAIN.1[..usize::from(first) - 1].iter().collect();
    let run = |r: u64| {
        let own = |i: Party| 1000 * r + 500 + u64::from(i);
        for &i in copied {
            let set = demo::signer_set(PLAIN.0.row(), usize::from(i) - 1);
            let bytes = |j: Party| source("copies/bytes", j.into(), own(i));
            let earlier = honest(&PLAIN, set, &name("copies/name", own(i)), bytes, &own(i).to_le_bytes());
            assert_eq!(earlier.replies[0][sets::place(set, i)], committed(&PLAIN, i, own(i), own(i)).1.1);
        }
        let open = |n: u64| {
            let old = copied.iter().map(|&i| committed(&PLAIN, i, own(i), own(i)));
            let new = good.iter().map(|&i| committed(&PLAIN, i, 1000 * r + n, 1000 * r + n));
            lying(&PLAIN, SET, old.chain(new).collect(), MESSAGE, n, &turned(&PLAIN.0, n))
        };
        hunt(&all(&PLAIN.1), &corrupt, size[1], open, &gain)
    };
    spread(size[0], run)
}

#[test]
fn snapshots_of_different_times_join_one_session() {
    let play = |first: Party, copied: &[Party], good: &[Party], size| {
        let corrupt: Vec<&Signer> = PLAIN.1[..usize::from(first) - 1].iter().collect();
        let gain = |x| signs(&PLAIN.0, &key_from(&PLAIN.0, &corrupt, SET, x));
        let runs = joined(first, copied, good, size, gain);
        format!(
            "{} corrupt, {} copied, {} good: {}",
            first - 1,
            copied.len(),
            good.len(),
            told(&runs, "a forgery")
        )
    };
    report(
        play(4, &[4, 5, 6, 7], &[], [60, 40]),
        "3 corrupt, 4 copied, 0 good: a forgery in 60 runs of 60, after 2.5 +- 0.1 sessions",
    );
    report(
        play(1, &[1, 2, 3, 4, 5, 6, 7], &[], [40, 40]),
        "0 corrupt, 7 copied, 0 good: a forgery in 40 runs of 40, after 3.8 +- 0.3 sessions",
    );
    report(
        play(4, &[4, 5, 6], &[7], [20, 6]),
        "3 corrupt, 3 copied, 1 good: a forgery in no run of 20, with 49 quotients from 120 sessions",
    );
    report(
        play(4, &[4], &[5, 6, 7], [20, 6]),
        "3 corrupt, 1 copied, 3 good: a forgery in no run of 20, with 47 quotients from 120 sessions",
    );
}

/// The same with the good signers left out. The coordinator makes up their digests and seeds, and lacks their masks.
#[test]
fn masks_stay_on_a_session_that_a_good_signer_has_not_bound() {
    let play = |copied: &[Party]| {
        let mut shares = vec![[0; 256]; 5];
        copied.iter().for_each(|&i| add(&mut shares, &share(at(&PLAIN.1, i), SET)));
        let runs = joined(4, copied, &[], [12, 6], |x| x == shares);
        format!(
            "3 corrupt, {} copied, the others left out: {}",
            copied.len(),
            told(&runs, "the shares of the copies")
        )
    };
    report(
        play(&[4, 5, 6]),
        "3 corrupt, 3 copied, the others left out: the shares of the copies in no run of 12, with 31 quotients from 72 sessions",
    );
    report(
        play(&[4]),
        "3 corrupt, 1 copied, the others left out: the shares of the copies in no run of 12, with 36 quotients from 72 sessions",
    );
    report(
        play(&[4, 5, 6, 7]),
        "3 corrupt, 4 copied, the others left out: the shares of the copies in 12 runs of 12, after 2.2 +- 0.2 sessions",
    );
}

/// Copies from between Reveal and Respond, in sessions of an honest coordinator in which all flag three attempts or more.
#[test]
fn a_copy_after_reveal_sends_all_flagged_responses() {
    let bytes = |n: u64, i: Party| source("later/bytes", i.into(), n);
    let session = |n: u64| (n, honest(&PLAIN, SET, &name("later/name", n), |i| bytes(n, i), MESSAGE));
    let sessions = spread(80, session);
    let (g, p) = (&PLAIN.0, |i| at(&PLAIN.1, i));
    let (mut same, mut other, mut sent, mut flagged) = (0, 0, 0, 0);
    for (n, x) in &sessions[..20] {
        let copy = || x.again(p(4), &bytes(*n, 4), MESSAGE);
        same += usize::from(copy().1 == x.replies[2][3]);
        let state = p(4).on_commit(&x.requests[0], &bytes(*n, 4)).unwrap().0;
        let state = ran(p(4).on_reveal(state, &x.requests[1], b"", MESSAGE)).unwrap().0;
        let mut seeds = x.requests[2].clone();
        seeds[LONG_HEAD] ^= 1;
        other += usize::from(ran(p(4).on_flag(state, &seeds)).is_ok());
        let own = ones(x.replies[2][3][LONG_HEAD].into());
        flagged += own.len();
        sent += own.chunks(2).map(|pair| responses(p(4), copy().0, pair).len()).sum::<usize>();
    }
    report(
        format!(
            "of 20 copies {same} send the same bits and {other} take another seed; {sent} of {flagged} flagged responses leave"
        ),
        "of 20 copies 20 send the same bits and 0 take another seed; 94 of 94 flagged responses leave",
    );
    let (mut count, mut releases, mut signed, mut shown) = (0, 0, 0, 0);
    for (n, x) in sessions.iter().filter(|x| x.1.flagged.count_ones() > 2) {
        let picks = x.picks(g, MESSAGE);
        count += 1;
        for (m, k) in ones(x.flagged).into_iter().enumerate() {
            let pick = picks[k].as_ref().unwrap();
            let sums = |last: Party| {
                let (mut sent, mut truth) = (vec![[0; 256]; 5], vec![[0; 256]; 5]);
                for i in 1..=last {
                    add(&mut sent, &responses(p(i), x.again(p(i), &bytes(*n, i), MESSAGE).0, &[k])[0]);
                    add(&mut truth, &bare(p(i), SET, &bytes(*n, i), k, &pick.c));
                }
                (sent, truth)
            };
            let (sent, truth) = sums(7);
            releases += usize::from(sent == truth);
            let verifies = |sig: Vec<u8>| harness::stock::verifies(g.public_key(), b"", MESSAGE, &sig);
            signed += usize::from(combine(g, pick, &sent).is_some_and(verifies));
            // Party 7 is good, and has answered the first two attempts alone. Its first response joins the sum.
            let (first, (mut sent, mut truth)) = (x.asked()[0], sums(6));
            add(&mut sent, &pack::take(&x.replies[3][6][LONG_HEAD..], 23, 5));
            add(&mut truth, &bare(p(7), SET, &bytes(*n, 7), first, &picks[first].as_ref().unwrap().c));
            assert!(m > 0 || sent == truth);
            shown += usize::from(m > 1 && sent == truth);
        }
    }
    report(
        format!(
            "all copied: {count} sessions give {releases} releases and {signed} signatures on the approved message"
        ),
        "all copied: 5 sessions give 17 releases and 14 signatures on the approved message",
    );
    report(
        format!("one good signer: {shown} of {} further sums are free of masks", releases - 2 * count),
        "one good signer: 0 of 7 further sums are free of masks",
    );
}

/// Group estimates at 3 of 10. Two signers are corrupt and the third is copied, or all three repeat their bytes.
#[test]
fn group_estimates_lose_the_key_at_two_uses() {
    let row = Row::find_form(2, 3, 10, 0, false).unwrap();
    let made = demo::keygen_until(&mut Meter::new(10), &row, Seeds::Fixed("ramp-sessions/groups")).unwrap();
    let (key, set) = ((made.0, made.1), 0b111);
    let corrupt: Vec<&Signer> = key.1[..2].iter().collect();
    let beside = |copied: bool| {
        let run = |r: u64| {
            let open = |n: u64| {
                let number = 100 * r + if copied { 0 } else { n };
                lying(&key, set, vec![committed(&key, 3, number, number)], MESSAGE, n, &turned(&key.0, n))
            };
            hunt(&all(&key.1), &corrupt, 6, open, |x| signs(&key.0, &key_from(&key.0, &corrupt, set, x)))
        };
        told(&spread(20, run), "a forgery")
    };
    report(
        format!("2 corrupt, 1 copied: {}", beside(true)),
        "2 corrupt, 1 copied: a forgery in 20 runs of 20, after 2.0 +- 0.0 sessions",
    );
    report(
        format!("2 corrupt, 1 good: {}", beside(false)),
        "2 corrupt, 1 good: a forgery in no run of 20, with 60 quotients from 120 sessions",
    );
    let public = |repeating: Party| {
        let session = |n: u64| {
            let bytes = |i: Party| source("groups/bytes", i.into(), if i <= repeating { 0 } else { n });
            honest(&key, set, &name("groups/name", n), bytes, &n.to_le_bytes())
        };
        format!(
            "{repeating} of 3 repeat: {} of 190 pairs of sessions give the key",
            keys_in(&key.0, &spread(20, session))
        )
    };
    report(public(3), "3 of 3 repeat: 28 of 190 pairs of sessions give the key");
    report(public(2), "2 of 3 repeat: 0 of 190 pairs of sessions give the key");
}
