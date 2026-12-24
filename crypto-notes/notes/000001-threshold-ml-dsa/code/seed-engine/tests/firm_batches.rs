//! Firm batches with each number of preparers, on one set for each, against the clear and against lies.
mod common;

use common::dealt;
use common::firm::{Batch, End, Moves, batch, coins, crews, others, request, some, terms};
use common::moves::SEEDS;
use seed_engine::firm::crew::Crew;
use seed_engine::firm::{Fault, rule};
use seed_engine::program::{Family, Form, Program, Ring};
use seed_engine::run::Run;
use seed_engine::run::firm::Phase;
use seed_engine::{Abort, fp};

type Sent<'a> = &'a mut dyn FnMut(usize, &mut [Vec<u8>], &mut [Run]);
type Lie<'a> = &'a mut dyn FnMut(usize, &[Vec<u8>], &mut [Vec<u8>]);

fn played((f, m, lanes): (usize, usize, usize), rules: u64, sent: Sent, lie: Lie) -> (Batch, End) {
    let t = terms(f);
    let (keys, set) = (dealt(&t, SEEDS), some(&t, m));
    let play = Batch::new(&t, set, lanes);
    let end =
        batch(&keys, &crews(&keys, set), &play, 0, Moves { rules, alter: &mut |_, _, _| {}, sent, lie });
    (play, end)
}

fn honest(size: (usize, usize, usize)) -> (Batch, End) {
    played(size, 0, &mut |_, _, _| {}, &mut |_, _, _| {})
}

fn all(end: &End, phase: Phase) -> bool {
    end.phases().iter().all(|p| *p == phase)
}

const SIZES: [(usize, usize, usize); 5] = [(1, 3, 90), (1, 4, 90), (2, 5, 90), (2, 6, 90), (2, 7, 90)];

#[test]
fn honest_batches_are_ready_with_true_values() {
    for f in 1..4 {
        for m in 2 * f + 1..3 * f + 2 {
            let (play, end) = honest((f, m, 300));
            assert!(all(&end, Phase::Ready), "{f} {m} {:?} {:?}", end.stops, end.fault);
            assert!(end.relay.ended() && play.wrong(&end) == 0);
            assert!(end.runs.iter().all(|r| r.views() == end.relay.views()));
        }
    }
}

#[test]
fn slots_fold_with_whole_groups() {
    let (play, end) = honest((2, 6, 70_000));
    assert!(all(&end, Phase::Ready) && play.wrong(&end) == 0);
    let (_, rings) = play.plan.tally_of(0);
    assert!(rings.iter().all(|r| r.2 == [0, 1]) && rings[0].1[..2] == [8, 8]);
}

/// A changed bit in any vector of a message names its sender, or fails the tally at all parties and at the coordinator.
#[test]
fn a_false_message_names_its_sender_or_fails_the_tally() {
    for size in SIZES {
        let (play, _) = honest(size);
        let (mut failed, mut named) = (0, 0);
        for r in 1..play.plan.rounds() - 1 {
            for (k, place) in play.plan.places_in(r).into_iter().enumerate() {
                let ids = play.plan.targets();
                let Some(i) = (0..ids.len()).rev().find(|&i| !play.plan.carried_at(place, ids[i]).is_empty())
                else {
                    continue;
                };
                let at = play.plan.carried_at(place, ids[i]);
                let flip = |step: usize, sent: &mut [Vec<u8>], _: &mut [Run]| {
                    if step == r + 1 {
                        sent[i][at.start + k % at.len()] ^= 1;
                    }
                };
                let (_, end) = played(size, 0, &mut { flip }, &mut |_, _, _| {});
                let closed = all(&end, Phase::Closed) && end.relay.passed() == Some(false);
                assert!(closed || end.fault == Some(Fault::Named(1 << ids[i])), "{size:?} {r} {k}");
                (failed, named) = (failed + closed as usize, named + !closed as usize);
            }
        }
        assert!(failed > 10 && named > 10, "{size:?} {failed} {named}");
    }
}

#[test]
fn a_false_reply_to_one_party_leaves_nobody_ready() {
    for size in SIZES {
        let rounds = honest(size).0.plan.rounds();
        for step in 0..rounds + 2 {
            let lie = |at: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
                if at == step && !replies[1].is_empty() {
                    replies[1][0] ^= 1;
                }
            };
            let (play, end) = played(size, 0, &mut |_, _, _| {}, &mut { lie });
            let empty = step > 1 && play.plan.replied(step - 1, end.ids[1]) == 0;
            assert_eq!(end.phases().contains(&Phase::Ready), empty, "{size:?} {step}");
        }
    }
}

#[test]
fn malformed_messages_false_reveals_and_false_preimages_name_their_senders() {
    for size in SIZES {
        let rounds = honest(size).0.plan.rounds();
        for (step, cut) in
            (0..rounds + 3).map(|s| (s, true)).chain([1, rounds + 1, rounds + 2].map(|s| (s, false)))
        {
            let alter = |at: usize, sent: &mut [Vec<u8>], _: &mut [Run]| match (at == step, cut) {
                (true, true) => sent[2].push(0),
                (true, false) => sent[2][5] ^= 4,
                _ => {}
            };
            let (_, end) = played(size, 0, &mut { alter }, &mut |_, _, _| {});
            assert_eq!((end.fault, end.steps), (Some(Fault::Named(1 << end.ids[2])), step));
        }
    }
}

#[test]
fn a_false_term_under_a_true_commit_fails_at_all() {
    for size in SIZES {
        let rounds = honest(size).0.plan.rounds();
        for (step, phase) in [(0, Phase::Apart), (rounds, Phase::Closed)] {
            let bend = |at: usize, sent: &mut [Vec<u8>], runs: &mut [Run]| {
                if at == step {
                    sent[0] = runs[0].bend_entry(3, 1).to_vec();
                }
            };
            let (_, end) = played(size, 0, &mut { bend }, &mut |_, _, _| {});
            assert!(all(&end, phase) && end.fault.is_none() && end.relay.passed() == Some(false));
            assert!(end.stops.iter().all(|s| *s == Some((step + 1, Abort::Test))));
        }
    }
}

/// An entry with a set padding bit in F or P26 names its sender. A coordinator may pass the lists on all the same.
#[test]
fn a_malformed_entry_under_a_true_commit_fails_at_all() {
    for size in SIZES {
        let (keys, plan) = (dealt(&terms(size.0), SEEDS), honest(size).0.plan);
        let rounds = plan.rounds();
        assert_eq!(plan.last_tally(), (rounds - 1, vec![Ring::K, Ring::F, Ring::P26]));
        for (i, at, by) in (0..size.1).flat_map(|i| [(i, 63, 0x80), (i, 96, 0x80), (i, 96, 0)]) {
            let mut lists = Vec::new();
            let mut bend = |step: usize, sent: &mut [Vec<u8>], runs: &mut [Run]| {
                if step == rounds {
                    sent[i] = runs[i].bend_entry(at, by).to_vec();
                } else if step == rounds + 1 {
                    lists = others(sent);
                }
            };
            let mut pass = |step: usize, sent: &[Vec<u8>], replies: &mut [Vec<u8>]| {
                if step == rounds + 1 {
                    replies.clone_from_slice(&others(sent));
                }
            };
            let (_, mut end) = played(size, 0, &mut bend, &mut pass);
            // The control: with no change of the entry the same lists pass.
            if by == 0 {
                assert!(all(&end, Phase::Ready) && end.fault.is_none());
                continue;
            }
            assert_eq!((end.fault, end.steps), (Some(Fault::Named(1 << end.ids[i])), rounds + 1));
            for ((run, &j), list) in end.runs.iter_mut().zip(&end.ids).zip(&lists) {
                assert_eq!(run.take(&keys[j], list), Err(Abort::Test), "{size:?} {i} {at} {j}");
            }
            assert!(all(&end, Phase::Closed));
        }
    }
}

/// Moves the entry of rank 0 in all lists so that each ring sums to zero, or puts such an entry with no salt there.
fn cancel(sent: &[Vec<u8>], replies: &mut [Vec<u8>], salt: bool) {
    let mut entry = sent[0].clone();
    let (mut long, mut short) = ([0u32; 11], [0u32; 26]);
    entry[..32].fill(0);
    for m in &sent[1..] {
        (0..32).for_each(|i| entry[i] ^= m[i]);
        let (a, b) = (seed_engine::wire::take_f(&m[32..64]).unwrap(), fp::take(&m[64..97], 26).unwrap());
        (0..11).for_each(|i| long[i] = mldsa::ring::sub(long[i], a.0[i]));
        (0..26).for_each(|i| short[i] = fp::sub(short[i], b[i]));
    }
    let mut rest = Vec::new();
    seed_engine::wire::put_f(&mut rest, &seed_engine::fq::F(long));
    seed_engine::wire::put_values(&mut rest, &short, 10);
    entry[32..97].copy_from_slice(&rest);
    if !salt {
        entry[97..].fill(0);
    }
    replies[1..].iter_mut().for_each(|r| r[..129].copy_from_slice(&entry));
}

#[test]
fn a_cheater_that_reveals_last_cannot_cancel_the_sum() {
    for rules in [0, rule::COMMIT] {
        let (play, _) = honest(SIZES[1]);
        let (rounds, at) =
            (play.plan.rounds(), play.plan.carried_at(play.plan.place_of(play.cells[0].z[0]), 0));
        let flip = |step: usize, sent: &mut [Vec<u8>], _: &mut [Run]| sent[0][at.start] ^= (step == 2) as u8;
        let lie = |step: usize, sent: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            if step == rounds + 1 {
                cancel(sent, replies, true);
            }
        };
        let (_, end) = played(SIZES[1], rules, &mut { flip }, &mut { lie });
        assert_eq!(end.phases()[1..].iter().all(|p| *p == Phase::Locked), rules != 0);
    }
}

#[test]
fn nobody_passes_without_the_reveal_of_an_honest_party() {
    for rules in [0, rule::SALT] {
        let rounds = honest(SIZES[1]).0.plan.rounds();
        let lie = |step: usize, sent: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            if step == rounds + 1 {
                cancel(sent, replies, false);
            }
        };
        let (_, end) = played(SIZES[1], rules, &mut |_, _, _| {}, &mut { lie });
        assert_eq!(end.phases()[1] == Phase::Closed, rules == 0);
    }
}

#[test]
fn a_party_is_ready_on_all_preimages_only() {
    for rules in [0, rule::LOCK] {
        let (rounds, mut kept) = (honest(SIZES[0]).0.plan.rounds(), Vec::new());
        let mut lie = |step: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            if step == rounds + 2 {
                kept = replies[0].clone();
                replies[0][40] ^= 1;
            }
        };
        let (_, mut end) = played(SIZES[0], rules, &mut |_, _, _| {}, &mut lie);
        assert_eq!(end.phases()[0], if rules == 0 { Phase::Locked } else { Phase::Ready });
        assert!(end.runs[0].finish(&kept[1..]).is_err());
        assert_eq!(end.runs[0].finish(&kept).is_ok(), rules == 0);
    }
}

#[test]
fn an_ended_batch_keeps_its_points_and_takes_no_step() {
    let t = terms(1);
    let (keys, rounds) = (dealt(&t, SEEDS), honest(SIZES[1]).0.plan.rounds());
    let bend = |at: usize, sent: &mut [Vec<u8>], runs: &mut [Run]| {
        if at == rounds {
            sent[0] = runs[0].bend_entry(40, 1).to_vec();
        }
    };
    let (play, mut end) = played(SIZES[1], 0, &mut { bend }, &mut |_, _, _| {});
    let run = &mut end.runs[1];
    assert!(run.take(&keys[1], &[]).is_err() && run.send(&keys[1]).is_err() && run.finish(&[0; 96]).is_err());
    assert!(run.phase() == Phase::Closed && !run.bits(play.cells[0].z[0]).is_empty());
    assert_eq!(end.relay.round_firm(&vec![vec![0; 32]; 4]), Err(Fault::Order));
}

#[test]
fn programs_and_starts_that_break_a_rule_are_refused() {
    let t = terms(1);
    let built = |t, set, more: &dyn Fn(&mut Program)| {
        let mut p = Program::firm(t, set);
        let x = p.source(Family::All, Ring::Bit, 8);
        p.open(Form::linear(x), set, 0);
        more(&mut p);
        p.finish()
    };
    assert!(
        built(&t, 7, &|_| {}).is_ok() && built(&t, 3, &|_| {}).is_err() && built(&t, 31, &|_| {}).is_err()
    );
    let plain = seed_engine::keys::Terms { slots: 1, ..t };
    assert!(built(&plain, 7, &|_| {}).is_err());
    let claim = |family| {
        move |p: &mut Program| {
            let x = p.source(family, Ring::Bit, 8);
            p.claim(Form::linear(x));
        }
    };
    assert!(
        built(&t, 7, &claim(Family::Known(1, 0))).is_ok() && built(&t, 7, &claim(Family::One(1))).is_err()
    );
    assert!(built(&t, 7, &|p| _ = p.loose(Ring::K, 1, 0, 7, 1)).is_err());
    assert!(built(&t, 7, &|p| _ = p.source_in(Family::All, Ring::Residue, 3, 1)).is_err());
    let keys = dealt(&t, SEEDS);
    let start = |crew: &Crew, firm: bool| {
        let ((mut salts, request), plan) = (request(&keys, 7, 0), built(&t, 7, &|_| {}).unwrap());
        match firm {
            true => {
                Run::start_firm(&keys[0], crew, salts.remove(0), (&request, b""), plan, &coins(0, 0)).is_ok()
            }
            false => Run::start(&keys[0], salts.remove(0), &request, b"", plan).is_ok(),
        }
    };
    let crew = |j: usize, set| Crew::new(&keys[j], &common::KID, set).unwrap();
    assert!(start(&crew(0, 7), true) && !start(&crew(0, 7), false));
    assert!(!start(&crew(0, 11), true) && !start(&crew(1, 7), true));
}

#[test]
fn changed_messages_and_replies_end_without_a_panic_or_a_false_output() {
    let s = &mut seed_engine::hash::oracle("test/changes", &[]);
    let mut next = |m: usize| seed_engine::hash::below_q(s) as usize % m.max(1);
    for case in 0..400 {
        let size = SIZES[case % SIZES.len()];
        let (step, i, how, at) = (next(24), next(size.1), next(4), next(1 << 20));
        let change = |m: &mut Vec<u8>| match (how, m.len()) {
            (0, _) | (_, 0) => m.push(7),
            (1, len) => m.truncate(at % len),
            (2, len) => m[at % len] = 0xff,
            (_, len) => m[at % len..].fill(0),
        };
        let (mut sent, mut lie) = (
            |now: usize, m: &mut [Vec<u8>], _: &mut [Run]| {
                _ = (now == step && case % 2 == 0).then(|| change(&mut m[i]))
            },
            |now: usize, _: &[Vec<u8>], m: &mut [Vec<u8>]| {
                _ = (now == step && case % 2 == 1).then(|| change(&mut m[i]))
            },
        );
        let (play, end) = played(size, 0, &mut sent, &mut lie);
        assert!(!all(&end, Phase::Ready) || play.wrong(&end) == 0);
        assert!(case % 2 == 1 || end.fault.is_none_or(|x| x == Fault::Named(1 << end.ids[i])));
    }
}

#[test]
fn firm_programs_take_no_covering_and_no_parts() {
    let t = terms(1);
    let plan = |with: &dyn Fn(&mut Program)| {
        let mut p = Program::firm(&t, 15);
        with(&mut p);
        let x = p.source(Family::All, Ring::Bit, 8);
        p.keep(Form::product(x, x, None), 15, 0);
        p.finish().is_ok()
    };
    assert!(plan(&|_| {}) && !plan(&Program::on_covering) && !plan(&Program::in_parts));
    let all = seed_engine::family::Family::covering(4, 1, 1, &[1, 2, 4, 8]).unwrap();
    let on = seed_engine::keys::deal_on(&t, &all, &[5; 64], &[1; 64]).unwrap();
    assert!(Crew::new(&dealt(&t, SEEDS)[0], &[2; 64], 15).is_ok());
    assert_eq!(Crew::new(&on[0], &[2; 64], 15).err(), Some(Abort::Order));
}
