//! Cases, tails and calls that a cheater or a lying coordinator makes up. Each refusal stands beside a twin that passes.
mod common;

use common::play::{Play, stock};
use common::{Lie, World, last, once};
use frazil_robust::Abort::{self, Malformed, Order, Test, Used};
use frazil_robust::ahead::Stage;
use frazil_robust::audit::Sums;
use frazil_robust::batch::{self, DESCRIBED, Layout, Opening};
use frazil_robust::items::Source;
use frazil_robust::letter::*;
use frazil_robust::{Group, Party, case, holder};
use harness::{Meter, seed::Seeds};
use seed_engine::firm::account::summarize;
use seed_engine::firm::claims::{Signer, Tag};
use seed_engine::firm::rule::{LOCK, TRUE_ROWS};
use seed_engine::firm::tally::Birth;
use seed_engine::hash::digest;
use seed_engine::name::Request;
use std::{cell::RefCell, collections::BTreeSet, rc::Rc};

type Case = (Vec<u8>, Vec<u8>);

fn body(attempts: usize) -> Vec<u8> {
    frazil_robust::Order { attempts, kits: 2, coins: 1, short: true, late: [1; 32] }.encode()
}

/// A batch of two attempts that never ran.
fn birth(group: &Group, preparers: u32) -> Birth {
    Birth { kid: group.kid, setup: group.setup, preparers, body: body(2), held: [1; 64], salts: [1; 64] }
}

/// A case of each kind from 1 to 6, with what goes beside it. The signers of the dispute are 1, 2 and 3.
fn cases(w: &mut World, preparers: u32) -> [Case; 6] {
    let birth = birth(w.parties[0].group(), preparers);
    cases_on(w, &birth, vec![0; 2 * DESCRIBED])
}

/// The same on this batch of two attempts, with these descriptions.
fn cases_on(w: &mut World, birth: &Birth, two: Vec<u8>) -> [Case; 6] {
    let (group, terms) = (w.parties[0].group().clone(), w.parties[0].inside().0.keys.terms);
    let (source, b) = (Source::new(&group, birth.clone()).unwrap(), birth.encode());
    let done = Opening::new(&terms, &source).unwrap().1.last_tally().0;
    let (one, beside) = (two[DESCRIBED..].to_vec(), |x: &[u8]| digest("frazil-robust/beside", &[x]));
    let record =
        [&[done as u8 + 1, 0, 0, 0], &batch::name(&group, &source, &[4; 64])[..], &vec![5; 64 * done]];
    [
        ([&[1, 14, 0, 0, 0][..], &[3; 128], &[0, 1, 0, 0, 0], &b].concat(), vec![]),
        ([&[2, 1, 0][..], &[9; 48], &[1; 64], &[2; 32], &b].concat(), vec![]),
        ([&[3][..], &b, &[1; 64], &[2; 32], &beside(&one), &[2]].concat(), one),
        ([&[4][..], &b, &[2]].concat(), vec![]),
        ([&[5][..], &b, &[4; 64], &beside(&two), &record.concat()].concat(), two),
        ([&[6][..], &b, &[3, 1, 0, 0, 0, 0, 0, 0, 0]].concat(), vec![]),
    ]
}

fn held(w: &mut World, (case, more): &Case, prover: usize) -> Result<(), Abort> {
    let h = w.parties[2].inside().0;
    case::held((&h.share, &h.keys), (case, more), &[prover], None).map(drop)
}

#[test]
fn cases_on_other_provers_items_or_forms() {
    let mut w = World::dealt(1, Seeds::Run(2), false);
    let (all, end) = (cases(&mut w, 0b1110), 1 + Source::BYTES);
    for x in &all {
        let longer = ([&x.0[..], &[0]].concat(), x.1.clone());
        let ends = [held(&mut w, x, 1), held(&mut w, x, 0), held(&mut w, x, 40), held(&mut w, &longer, 1)];
        assert_eq!(ends, [Ok(()), Err(Order), Err(Order), Err(Malformed)], "{}", x.0[0]);
    }
    let wide = cases(&mut w, 15);
    assert!(held(&mut w, &wide[0], 0) == Err(Order) && held(&mut w, &wide[1], 0).is_ok());
    // The case, the byte that changes, its value and the refusal.
    for (kind, at, x, why) in [
        (2, 0, 0, Malformed),
        (2, 0, 7, Malformed),
        (2, 1, 2, Order),
        (3, end + 96, 0, Malformed),
        (4, 1, 0b110, Order),
        (4, 1, 0b11110, Order),
        (4, end, 4, Malformed),
        (5, end, 0, Order),
        (5, end + 64, 0, Malformed),
        (6, end, 4, Order),
        (6, end, 0, Order),
        (6, end, 1, Malformed),
        (6, end + 1, 2, Order),
        (6, end + 5, 1, Order),
    ] {
        let mut other = all[kind - 1].clone();
        other.0[at] = x;
        assert_eq!(held(&mut w, &other, 1), Err(why), "{kind} {at} {x}");
    }
    // The first of two sources is refused or taken, and the second one is missing.
    let mut two = all[0].clone();
    two.0[134] = 2;
    assert_eq!(held(&mut w, &two, 1), Err(Malformed));
    two.0[138] = 0b110;
    assert_eq!(held(&mut w, &two, 1), Err(Order));
    // The first of two sources lacks a signer, or holds all.
    for (preparers, end) in [(0b0111, Err(Order)), (0b1111, Ok(()))] {
        let first = birth(w.parties[0].group(), preparers).encode();
        let both = [&two.0[..138], &first, &all[0].0[138..]].concat();
        assert_eq!(held(&mut w, &(both, vec![]), 1), end);
    }
    // Descriptions of another length under their digest, a record that ends early, and rows of a dead batch.
    let (mut short, mut early) = (all[2].clone(), all[4].clone());
    short.1.pop();
    short.0[end + 96..end + 160].copy_from_slice(&digest("frazil-robust/beside", &[&short.1]));
    early.0.truncate(early.0.len() - 64);
    early.0[end + 128] -= 1;
    assert_eq!([held(&mut w, &short, 1), held(&mut w, &early, 1)], [Err(Malformed); 2]);
    let mut row = |row: [u8; 2], more: &[u8]| {
        held(&mut w, &([&all[5].0[..end], &row, &[0; 7], more].concat(), vec![]), 1)
    };
    assert!(row([0, 0], &[]).is_ok() && row([1, 1], &[0; 64]).is_ok() && row([1, 2], &[0; 64]) == Err(Order));
}

/// A build that counts one more sum gives the number of a wire to another one, and so finds another origin.
#[test]
fn a_case_on_a_lane_names_the_origin_of_its_wire() {
    let mut w = World::dealt(1, Seeds::Run(2), false);
    let (group, terms) = (w.parties[0].group().clone(), w.parties[0].inside().0.keys.terms);
    let birth = birth(&group, 0b1110);
    let source = Source::new(&group, birth.clone()).unwrap();
    let plan = Layout::new(&group.profile, &terms, &source).unwrap().1;
    let all: Vec<_> = plan.all_wires().iter().map(|x| (x.0.number() as u32, plan.origin(x.0))).collect();
    let drawn: Vec<_> = all.iter().filter(|x| !x.1.is_empty()).collect();
    let apart: BTreeSet<_> = drawn.iter().map(|x| &x.1).collect();
    assert!(apart.len() == drawn.len() && [0, 1].iter().all(|low| apart.iter().any(|x| x[0] == *low)));
    let mut lane = |number: u32, origin: &[u8]| {
        let case = [&[6][..], &birth.encode(), &[2], &number.to_le_bytes(), &[0; 4], origin].concat();
        held(&mut w, &(case, vec![]), 1)
    };
    for pair in drawn.windows(2).step_by(drawn.len() / 60 + 1) {
        let (number, own) = pair[1];
        let ends = [lane(*number, own), lane(*number, &pair[0].1), lane(*number, &own[1..])];
        assert_eq!(ends, [Ok(()), Err(Order), Err(Malformed)]);
    }
    for at in 0..31 {
        let mut bad = drawn[1].1.clone();
        bad[at] ^= 1;
        assert_eq!(lane(drawn[1].0, &bad), Err(Order));
    }
    let sum = all.iter().find(|x| x.1.is_empty()).unwrap();
    assert_eq!([lane(sum.0, &[]), lane(sum.0, &drawn[0].1)], [Err(Order); 2]);
}

/// Holder 2 is in the run for u. A case names the descriptions that it holds, or others, which come beside it or do not.
#[test]
fn descriptions_from_memory_give_the_digest_of_the_case() {
    let [mut w, mut copy] = [(); 2].map(|_| World::dealt(1, Seeds::Run(2), false).small(2));
    let ends = Rc::new(RefCell::new(Vec::new()));
    let log = ends.clone();
    w.short = true;
    w.lie = Some(Box::new(move |j, p, _, _| {
        let first = |s: &Stage| matches!(s, Stage::Run(run, _) if run.done() == 0);
        let Some(a) = p.ahead().filter(|a| j == 2 && first(&a.stage)) else { return };
        let [own, other] =
            [a.described(&[0, 1]), vec![0; 2 * DESCRIBED]].map(|x| cases_on(&mut copy, &a.source.birth, x));
        let h = copy.parties[2].inside().0;
        let held =
            |case: &[u8], more: &[u8]| case::held((&h.share, &h.keys), (case, more), &[1], Some(a)).map(drop);
        for (own, other) in [2, 4].map(|k| (&own[k], &other[k])) {
            log.borrow_mut().push([held(&own.0, &[]), held(&other.0, &other.1), held(&other.0, &[])]);
        }
    }));
    w.batch(&mut Meter::new(4));
    assert_eq!(ends.take(), [[Ok(()), Ok(()), Err(Malformed)]; 2]);
}

/// A tail on two plain rows in F (the mark 2), which this signer signs as j.
fn tail(group: &Group, (j, ring): (usize, u8), mut signer: Signer, case: &[u8]) -> Vec<u8> {
    let mut out =
        [&[j as u8, 0, ring][..], &digest("seed-engine/firm-rows", &[&[3, 1, 1, 2, 0, 0, 0]])].concat();
    out.extend([[7; 192].to_vec(), vec![0; 32]].concat());
    let length = (case.len() as u32).to_le_bytes();
    let summary = digest("seed-engine/firm-summary", &[&group.kid, &length, case, &out]);
    out.extend(signer.sign(&group.kid, Tag::Summary, &summary, &[]));
    out
}

#[test]
fn tails_come_from_others_by_rising_number_and_name_design_and_set_up() {
    let mut w = World::dealt(1, Seeds::Run(2), false);
    let (group, case, seeds) = (w.parties[0].group().clone(), cases(&mut w, 15)[1].0.clone(), w.seeds);
    let signer = |g: &Group, j| holder::signer(g, j, &seeds.get("claims", j, 0), &[9; 64]).unwrap().0;
    let mut ask = |tails: Vec<Vec<u8>>| {
        let parts = [vec![case.clone(), vec![]], tails].concat();
        w.parties[2].take(None, &[&[ANSWER, parts.len() as u8 - 2], &join(&parts)[..]].concat()).map(drop)
    };
    let by = |all: &[usize]| all.iter().map(|&j| tail(&group, (j, 2), signer(&group, j), &case)).collect();
    assert!(ask(by(&[0])).is_ok() && ask(by(&[0, 1, 3])).is_ok());
    for provers in [&[][..], &[0, 0], &[1, 0], &[2], &[0, 1, 2, 3]] {
        assert_eq!(ask(by(provers)), Err(Malformed), "{provers:?}");
    }
    let (mut other, plain) = (group.clone(), Signer::new(&seeds.get("claims", 0, 0), 0, &[9; 64]).unwrap().0);
    other.setup[0] ^= 1;
    for signer in [signer(&other, 0), plain] {
        assert_eq!(ask(vec![tail(&group, (0, 2), signer, &case)]), Err(Test));
    }
    // The first refusal decides, among signatures from the first tail on and among values from the last one down.
    let one = |j, ring, g: &Group| tail(&group, (j, ring), signer(g, j), &case);
    assert_eq!(ask(vec![one(0, 2, &other), one(2, 2, &group)]), Err(Test));
    assert_eq!(ask(vec![one(2, 2, &group), one(3, 2, &other)]), Err(Malformed));
    assert_eq!(ask(vec![one(0, 2, &group), one(1, 1, &group)]), Err(Malformed));
    // The case fixes the ring.
    assert_eq!(ask(vec![tail(&group, (0, 1), signer(&group, 0), &case)]), Err(Malformed));
}

#[test]
fn a_batch_opens_and_accounts_only_in_turn_and_once() {
    let mut w = World::dealt(1, Seeds::Run(2), false).small(3);
    w.short = true;
    w.lie = Some(Box::new(|j, p, b, _| {
        let mut ask = |x: &[u8]| p.take(None, x).map(drop);
        let calls: &[(&[u8], _)] = match (last(b).0, j) {
            (STEP, 1) => &[
                (&[QUESTION; 1], Err(Order)),
                (&[ACCOUNT, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0], Err(Order)),
                (&[ACCOUNT, 5], Err(Order)),
                (&[ACCOUNT, 3], Err(Order)),
                (&[KEYS], Err(Order)),
            ],
            (SUMS, 1) => &[
                (&[ACCOUNT, 4], Err(Order)),
                (&[KEYS, 0], Err(Order)),
                (&[KEYS], Ok(())),
                (&[KEYS], Err(Order)),
                (&[ACCOUNT, 4], Ok(())),
                (&[ACCOUNT, 3], Err(Used)),
            ],
            (SUMS, 2) => &[(&[ACCOUNT, 3], Ok(())), (&[ACCOUNT, 3], Err(Used))],
            _ => &[],
        };
        calls.iter().for_each(|(x, end)| assert_eq!(ask(x), *end, "{x:?}"));
    }));
    w.batch(&mut Meter::new(4));
    assert!(w.coordinator.counts().events == 0 && w.coordinator.free()[0] == 2);
}

/// Hands these calls to holder 2 beside each letter of a kind, and gives their ends by round.
fn beside(kind: u8, calls: Vec<Vec<u8>>, mut lie: Lie) -> (World, Vec<Vec<Result<(), Abort>>>) {
    let (mut w, ends) = (World::dealt(1, Seeds::Run(2), false).small(3), Rc::new(RefCell::new(Vec::new())));
    let log = ends.clone();
    w.short = true;
    w.lie = Some(Box::new(move |j, p, b, x| {
        lie(j, p, b, x);
        if j == 2 && last(b).0 == kind {
            log.borrow_mut().push(calls.iter().map(|c| p.take(None, c).map(drop)).collect());
        }
    }));
    w.batch(&mut Meter::new(4));
    (w, ends.take())
}

/// Claims on values (kind 5), a signed value of a key (kind 8) and an account on a drawn lane.
#[test]
fn values_of_a_batch_are_claimed_after_its_opening_alone() {
    let ask = |kind, set| [&[QUESTION, kind, 1, 4, 0, 0, 0, 0, 0, 0, 0, set][..], &[0; 11]].concat();
    let calls = vec![ask(5, 0), ask(8, 7), vec![ACCOUNT, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0]];
    assert_eq!(beside(QUESTION, calls.clone(), once(1, STEP, 9, 9)).1[0], [Ok(()); 3]);
    // The engine's rule on the lock does not leave this test out.
    for (kind, rules) in [(JOIN, 0), (STEP, 0), (SUMS, 0), (STEP, LOCK)] {
        let (w, live) = beside(kind, calls.clone(), Box::new(move |_, p, _, _| p.leave_out((0, rules))));
        assert!(live.iter().flatten().all(|end| *end == Err(Order)) && w.coordinator.free()[0] == 2);
    }
}

/// A case on another batch carries the description of a live nonce. The values on it are the same then and later.
#[test]
fn a_nonce_in_memory_serves_its_own_batch_alone() {
    let mut w = World::dealt(1, Seeds::Run(2), false).small(3);
    w.short = true;
    let seen = Rc::new(RefCell::new((Vec::new(), Vec::new())));
    let s = seen.clone();
    w.lie = Some(Box::new(move |j, p, _, _| {
        let live = p.ahead().filter(|a| matches!(a.stage, Stage::Run(..))).map(|a| a.described(&[1]));
        let (Some(text), mut s) = (live, s.borrow_mut()) else { return };
        if j == 1 && s.0.is_empty() {
            p.leave_out((0, TRUE_ROWS));
            let h = p.inside().0;
            let (group, terms) = (h.share.group().clone(), h.keys.terms);
            let source = Source::new(&group, birth(&group, 15)).unwrap();
            let sent = [Sums::take(&group.profile, &vec![0; Sums::bytes(&group.profile)]).unwrap()];
            let form =
                || case::sums((&group, &terms, 1), (&source, &[4; 64], &[2; 32]), (&[1], &text), &sent);
            let (c, shadow) = form().unwrap();
            let account = case::prove(h, (&c, &text), shadow, None).unwrap();
            let tail = summarize(&h.roster, &group.kid, &c, form().unwrap().1, &account).ok().unwrap().tail;
            s.0 = [&[ANSWER, 1][..], &join(&[c, text, tail])].concat();
        } else if j == 2 && s.1.is_empty() && !s.0.is_empty() {
            s.1 = p.take(None, &s.0).unwrap();
        }
    }));
    w.batch(&mut Meter::new(4));
    w.rest(&mut Meter::new(4));
    let (letter, live) = seen.take();
    assert!(w.parties[2].ahead().is_none() && w.parties[2].take(None, &letter) == Ok(live));
}

#[test]
fn bytes_after_commit_name_their_sender() {
    let mut w = World::dealt(1, Seeds::Run(2), false).small(3);
    w.short = true;
    w.lie = Some(Box::new(|j, p, b, x| {
        if j == 1 && last(b).0 == STEP && p.ahead().is_some_and(|a| matches!(a.stage, Stage::Passed)) {
            x.as_mut().unwrap().push(0);
        }
    }));
    w.batch(&mut Meter::new(4));
    assert_eq!(w.coordinator.named(), 0b10);
}

#[test]
fn lists_have_16_positions_at_most_and_an_empty_ring_has_no_sketch() {
    let mut w = World::dealt(1, Seeds::Run(2), true).small(40);
    let items = stock(&mut w);
    let list = |w: &World, count: usize| {
        let positions: Vec<_> = (0..count).map(|i| (items[0][i], items[1][i])).collect();
        Play::new(w, 0b111, b"m", items[2][0], &positions)
    };
    assert_eq!(list(&w, 17).hand(&mut w, 1), Err(Malformed));
    let mut x = list(&w, 16);
    x.hand(&mut w, 1).unwrap();
    let p = &mut w.parties[1];
    p.take(None, &x.dispute(0, 1, 1)).unwrap();
    assert_eq!(p.take(None, &x.part(SKETCH, &[&[0, 1]])), Err(Order));
    assert!(p.take(None, &x.part(SKETCH, &[&[0, 0]])).is_ok());
}

#[test]
fn a_holder_joins_no_65th_batch() {
    let mut w = World::dealt(1, Seeds::Run(5), true).small(2);
    (0..64).for_each(|_| w.batch(&mut Meter::new(4)));
    let join = |p: &mut Party| {
        let (kid, setup) = (p.group().kid, p.group().setup);
        let salts = vec![p.take(None, &[SALT]).unwrap().try_into().unwrap(); 4];
        let r = Request { kid, setup, preparers: 15, outsiders: 0, body: body(2), salts };
        p.take(None, &[&[JOIN], &r.encode()[..]].concat()).map(drop)
    };
    assert_eq!(join(&mut w.parties[1]), Err(Order));
    w.parties[1].discard();
    assert_eq!(join(&mut w.parties[1]), Ok(()));
}
